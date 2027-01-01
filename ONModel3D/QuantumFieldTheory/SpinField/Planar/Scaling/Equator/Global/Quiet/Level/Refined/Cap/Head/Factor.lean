module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Match.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Head.Bound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The same exterior price for every inner matrix factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head


open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Entropy.PulseWord.Algebra hiding Cyclic
open Cap.Local (Ladder rail)
open Refined.Form (exterior)
open Corner.Mix (reading)
open Belt (Paid gaps)
open Cap.Window (head)
open Cap.Match (Represents)
open scoped InnerProductSpace Topology
open Filter

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {P Q R B L : VonNeumannAlgebra H}
    {U : Motion H} {Ω x a : H} {Y : H →L[ℂ] H} {s C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

variable [TopologicalSpace.SeparableSpace H]

structure Nested (P Q B : VonNeumannAlgebra H) (Ω : H) : Prop where
  inside : P ≤ Q
  outer : Q ≤ B
  inner : Approximable P
  matrix : Approximable Q
  beyond : UniqueCFT.Entropy.PulseWord.Algebra.Cyclic Q.commutant Ω
  middle : UniqueCFT.Entropy.PulseWord.Algebra.Cyclic (truncateRail Q P) Ω
  finite : FiniteInfo Ω P Q.commutant
  cost : Rail.Budget B Ω Q.commutant P

theorem Nested.factor (h : Nested P Q B Ω) (w : Vacuum Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω) :
    ∃ C, ∀ {L}, Factor L → L ≤ P →
      Represents u v (fun x => exterior L Q x Ω) C := by
  obtain ⟨C,hC,hf⟩ := price h.cost h.inside h.outer w.unit
  refine ⟨162*C*Projection.budget 31,?_⟩
  intro L hl hi
  have he := hi.trans h.inside
  have hd : Apart L Q.commutant := (show Apart Q.commutant L from anti he).symm
  have hm : truncateRail Q P ≤ truncateRail Q L :=
    le_meet.mpr ⟨truncateRail_le ..,((le_meet.mp (le_refl (truncateRail Q P))).2.trans (anti hi))⟩
  have ht := w.truncate_approximable h.matrix hl.approximable he h.beyond (h.middle.mono hm)
  refine Match.extend (m := 31) (C := C) u v ?_ w.unit ?_ hC ?_
  · constructor
    · intro x _ a ha
      simp only [exterior,Read.Mix.value_smul _ _ ha,Corner.Mix.reading_smul _ _ _ ha]
      ring
    intro x y l r hx hy hl' hr e
    have ha {z} (hz : Blend.Prepared B Ω z) :=
      Window.tested w.unit (Window.localize hz h.outer)
    exact Form.exterior_factor hl he ht (e.mono h.outer) w.unit (ha hx) (ha hy) (ha hl') (ha hr)
  · intro s hs Y hy hn hx
    have hp := Local.prepared_gap w h.inner h.matrix h.inside h.beyond h.middle h.finite
      (anti h.outer hy) hx
    have hg := hf s hs Y hy hn hx hp
    have h₁ := (hp.swap hx (show Apart Q.commutant P from anti h.inside).symm).mutual_mono hx hi
    rw [mutual_swap hx hd.symm,mutual_swap hx (show Apart Q.commutant P from anti h.inside)] at h₁
    have h₂ := Window.tested w.unit (Window.localize (show Blend.Prepared B Ω (Y Ω) from
      ⟨Y,hy,rfl⟩) h.outer)
    have h₃ := Corner.Mix.reading_mono h₂ w.unit (truncateRail_le Q L)
    have h₄ := Corner.Mix.reading_mono (h₂.mono w.unit h.inside) w.unit hi
    have h₅ := Corner.Mix.reading_mono (h₂.mono w.unit (truncateRail_le Q L)) w.unit hm
    simp only [exterior,Read.Mix.value_unit hx] at hg ⊢
    rw [abs_of_nonneg]
    · linarith only [h₁,h₄,h₅,abs_le.mp hg]
    linarith only [h₃,Corner.Mix.reading_nonneg L (Y Ω) w.unit,mutual_nonneg hx L Q.commutant]
  intro x z b hx hz hp ht'
  have hv := Read.Mix.value_tendsto hl hd (norm_pos_iff.mp (zero_lt_one.trans_eq hx.symm)) ht'
  have hr (A : VonNeumannAlgebra H) (hA : A ≤ Q) :=
    Transfer.reading w.unit hx hz hp ht' (hA.trans h.outer)
  exact (((hv.add (hr L he)).add (hr Q le_rfl)).sub (hr _ (truncateRail_le Q L)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Head
end
