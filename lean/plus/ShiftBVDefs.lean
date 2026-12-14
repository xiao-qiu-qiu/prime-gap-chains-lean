import TupleError

namespace PrimeGapChains

def extendTuple {ι : Type*} (g : ι → ℕ) (d : ℕ) : Option ι → ℕ := fun i => i.elim d g

@[simp] theorem extendTuple_none {ι : Type*} (g : ι → ℕ) (d : ℕ) :
    extendTuple g d none = d := rfl

@[simp] theorem extendTuple_some {ι : Type*} (g : ι → ℕ) (d : ℕ) (i : ι) :
    extendTuple g d (some i) = g i := rfl

end PrimeGapChains
