module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Slit.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Fiber.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Step

/-! The signed preparations used to test a cut may be taken from
any total family on the vacuum. Arbitrary positive radii and time
gaps preserve totality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit

open Selection.Threshold (Fiber)
open Cross.Ratio (step)
open Delete.Exterior (Motion)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {P : Fiber} [CompleteSpace P.E] {a t : ℝ}
    {G : Motion P} {o : P.E} {D : Set (P.E →L[ℝ] P.E)}

def tests (G : Motion P) (o : P.E) (D : Set (P.E →L[ℝ] P.E)) (a t : ℝ) :=
  {x | ∃ T ∈ D, x = step G t (G.L a (T o))}

def Total (o : P.E) (D : Set (P.E →L[ℝ] P.E)) : Prop :=
  ∀ x, x ∈ (Submodule.span ℝ {y | ∃ T ∈ D, y = T o}).topologicalClosure

theorem Total.dense (h : Total o D) (G : Motion P) (ha : 0 < a) (ht : 0 < t) (x : P.E) :
    x ∈ (Submodule.span ℝ (tests G o D a t)).topologicalClosure := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure]
  refine (Submodule.mem_orthogonal _ _).mpr fun b hb => ?_
  let R := (step G t).comp (G.L a)
  have hi : Function.Injective (adjoint R) := by
    simp only [R,step,ContinuousLinearMap.adjoint_comp,G.dual a ha,G.dual t ht,
      G.dual _ (inv_pos.mpr ht),inv_inv,G.symmetric]
    exact (Cross.Ratio.scale_injective G (inv_pos.mpr ha)).comp
      ((Cross.Ratio.scale_injective G ht).comp
        (G.injective.comp (Cross.Ratio.scale_injective G (inv_pos.mpr ht))))
  have hz : adjoint R b = 0 := by
    have hz : adjoint R b ∈ (Submodule.span ℝ {y | ∃ T ∈ D, y = T o})ᗮ := by
      refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
      induction hv using Submodule.span_induction with
      | mem _ hv =>
        obtain ⟨T,hT,rfl⟩ := hv
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact (Submodule.mem_orthogonal _ _).mp hb _
          (Submodule.subset_span ⟨T,hT,rfl⟩)
      | zero => rw [inner_zero_left]
      | add _ _ _ _ ih ik => rw [inner_add_left,ih,ik,add_zero]
      | smul _ _ _ ih => rw [inner_smul_left,ih,mul_zero]
    have hx := h (adjoint R b)
    rw [← Submodule.orthogonal_orthogonal_eq_closure] at hx
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hx _ hz)
  rw [hi (hz.trans (map_zero _).symm),inner_zero_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slit
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical

open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Modular.Inclusion (StandardAt)
open Thermal.Exclusion.Detection.Positive.Disk.Slit (Total)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {P : Set H} {Ω : H}
    {C : Conjugation H} {K m : H →L[ℂ] H}
    (h : Heated M D P C K m) (I : Submodule ℂ H) (hI : IsClosed (I : Set H))

local notation "F" => fiber h I hI
local notation "V" => value h I hI

def labels (A : VonNeumannAlgebra H) : Set ((F).E →L[ℝ] (F).E) :=
  {R | ∃ T ∈ A, ‖T‖ ≤ 1 ∧ ∃ hp : ∀ x ∈ P, T x ∈ P, R = lift h I hI T (h.real_keeps hp)}

theorem Bright.Generates.labels_total {A : VonNeumannAlgebra H} (hg : Bright.Generates A P)
    (k : StandardAt A Ω) {o : (F).E} (ho : V o = Ω) :
    Total o (labels h I hI A) := by
  refine fun x => hg.vacuum_span h I hI k _ (fun T ht hn hp => ?_) x
  let R := lift h I hI T (h.real_keeps hp)
  refine ⟨R o,⟨R,⟨T,ht,hn,hp,rfl⟩,rfl⟩,?_⟩
  rw [show V (R o) = T (V o) from value_lift h I hI _ _ o,ho]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical
end
