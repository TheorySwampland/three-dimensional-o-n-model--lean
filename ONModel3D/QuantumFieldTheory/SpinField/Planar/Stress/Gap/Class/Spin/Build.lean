module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Spin.Multiplet

/-!
# Recovering a whole tensor from either lattice polarization

First rotate the shear into a diagonal difference when necessary.
The raising bound then reconstructs a five-component multiplet.
Its columns have zero divergence, and the prescribed measurement
is the given vector itself.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

variable {c : Part} {m : ℕ}

namespace Class.Spin

open Grading

variable {E : Type} [AddCommGroup E] [Module ℝ E] {L U : Submodule ℝ E}
    {H : ℝ → Form E} {B : Form E} {A : Action E} {x : E} {d : ℝ}
    {J : Tier.Space → Module.End ℝ E}

theorem Parity.multiplet (hp : Parity A J L) (h : A.Law) (hb : A.Radial B)
    (hx : x ∈ L) (ha : Tier.Aligned J c x) :
    ∃ U, Multiplet A L U ∧ test U c = x := by
  obtain ⟨hy, hy'⟩ := hp.aligned_pole hx ha
  let y := pole A c x
  have hs : A.casimir y = (6:ℝ) • y := by
    have hh := hp.weight _ hy
    unfold Action.Spin at hh
    norm_num at hh
    exact hh
  obtain ⟨hq, hm⟩ := hp.diagonal_square hy hy'
  have ht := axes hb h hy'.ne hs hq hm
  refine ⟨_, ht.multiplet hy (hp.closed 0 _ hy) (hp.closed 1 _ hy) (hp.closed 2 _ hy)
    (L.add_mem (hp.closed 0 _ (hp.closed 0 _ hy)) hy), ?_⟩
  cases c with
  | diagonal => exact test_diagonal ..
  | shear =>
    rw [test_shear]
    change (-1/4:ℝ) • A.T 2 (A.T 2 x) = x
    rw [hp.shear_square hx ha]
    module

theorem tensor (hp : Parity A J (Tier.sector A L 4 3)) (h : A.Law)
    (hb : A.Radial B) (hx : x ∈ L) (ha : Tier.Aligned J c x)
    (hd : A.Primary 3 x) (hs : A.Spin 4 x) :
    ∃ U, Multiplet A (Tier.sector A L 4 3) U ∧ test U c = x ∧
      ∀ k, A.divergence (fun i => U i k) = 0 := by
  obtain ⟨U, hU, he⟩ := hp.multiplet h hb (Tier.mem_sector.mpr ⟨hx, hd, hs⟩) ha
  exact ⟨U, hU, he, hU.conserved hb h (fun _ hy => (Tier.mem_sector.mp hy).2.1)⟩

end Class.Spin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
