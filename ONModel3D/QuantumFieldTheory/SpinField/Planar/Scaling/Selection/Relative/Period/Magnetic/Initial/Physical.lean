module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.ConformalFieldTheory
import NonzeroQFT.AngularVolume
import Mathlib.Tactic.Ring

/-! Identify the price-normalized reading of a pure magnetic
diagram with the ordinary smeared moment. The factorial series
has no contribution from the collision sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial

open MeasureTheory Network Network.Flow Finset Metric Critical
open Slot (Local Mass point)
open QFTInfra.Foundation (Point Config)
open Critical.Interaction (Kernel)
open Packing (cube Points)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u q d : ℝ} {μ : FieldLaw 2}
    {Z : Field 2 → ℝ} {L : Table.Map (Local F u)} {g : Layout F u q} {η : Wide}
    {K : Kernel 2} {k : ℕ}

def Reads (g : Layout F u q) (η : Wide) (d : ℝ) (L : Table.Map (Local F u)) (K : Kernel 2) : Prop :=
  ∀ k (c : Fin k → Fin 2) (x : Points k), Good q x →
    N.eval _ (point η (g.diagram c x)) L = (∏ i, (g.unitAt x i).val^d) * K k c x

theorem Reads.integral (h : Reads g η d L K) (c : Fin k → Fin 2)
    {f : Fin 2 → RealTest} (hf : ∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) :
    (∫ x, g.reading η (fun j => ⇑(f j)) d L c x ∂Measure.pi (fun _ => cube)) =
      ∫ x : Config 2 k, K k c x * ∏ i, f (c i) (x i) := by
  let B := Set.univ.pi (fun _ : Fin k => closedBall (0 : Point 2) (1/2))
  have hb : (volume : Measure (Config 2 k)).restrict B = Measure.pi (fun _ => cube) :=
    Measure.restrict_pi_pi (fun _ : Fin k => (volume : Measure (Point 2)))
      (fun _ => closedBall 0 (1/2))
  have hw {x : Points k} (hn : (∏ i, f (c i) (x i)) ≠ 0) (i : Fin k) : ‖x i‖ ≤ q :=
    mem_closedBall_zero_iff.mp (hf _ (subset_tsupport _ (prod_ne_zero_iff.mp hn i (mem_univ _))))
  have hz (x : Points k) (hx : x ∉ B) : K k c x * ∏ i, f (c i) (x i) = 0 := by
    suffices (∏ i, f (c i) (x i)) = 0 by rw [this,mul_zero]
    by_contra hn
    have hq : q < 1/2 := (lt_of_le_of_lt
      (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans g.protect) g.pos.le))
      g.room).trans g.small
    exact hx (fun i _ => mem_closedBall_zero_iff.mpr ((hw hn i).trans hq.le))
  rw [← hb,← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_injective_config k)] with x hx
  unfold Layout.reading
  split_ifs with hGood
  · rw [h _ c x hGood,prod_mul_distrib]
    have he : (∏ i, (g.unitAt x i).val^(-d)) * (∏ i, (g.unitAt x i).val^d) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun i _ => by
        rw [← Real.rpow_add (g.unitAt x i).property,neg_add_cancel,Real.rpow_zero]
    rw [mul_assoc,← mul_assoc (∏ i, (g.unitAt x i).val^(-d)),he,one_mul,mul_comm]
  have he : (∏ i, f (c i) (x i)) = 0 := by
    by_contra hn
    exact hGood (good x hx (hw hn))
  rw [he,mul_zero]

def CompactPair (q : ℝ) (μ : FieldLaw 2) (Z : Field 2 → ℝ) (K : Kernel 2) : Prop :=
  ∀ k (c : Fin k → Fin 2) (f : Fin 2 → RealTest), (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
    (∫ x : Config 2 k, K k c x * ∏ i, f (c i) (x i)) =
      ∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * Z ω ∂μ.toMeasure

theorem Reads.exterior (h : Reads g η d L K) (hm : FirstZero.RegularLaw μ)
    (hZ : MemLp Z 2 μ.toMeasure) (hp : CompactPair q μ Z K) :
    Exterior g η d μ L Z := by
  have hh (k) (c : Fin k → Fin 2) (f : Fin 2 → RealTest)
      (hf : ∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) :=
    (h.integral c hf).trans (hp k c f hf)
  refine ⟨hm,hZ,?_,hh⟩
  have ht := hh 0 Fin.elim0 (fun _ => 0) (by simp)
  have he (x : Points 0) : g.diagram Fin.elim0 x =
      ⟨Placement.empty,Placement.valid_empty F u⟩ := by
    apply Subtype.ext
    rw [g.diagram_val _ (fun i => Fin.elim0 i)]
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  have hv (x : Points 0) : g.reading η (fun _ => ⇑(0 : RealTest)) d L Fin.elim0 x =
      N.eval _ (Report.vacuum F u η) L := by
    rw [Layout.reading,ite_eq_left (show Good q x from fun i => Fin.elim0 i),
      Fintype.prod_empty,one_mul,he]
    rfl
  simp only [hv,Fintype.prod_empty,one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

theorem Reads.vacuum (h : Reads g η d L K) (hm : FirstZero.RegularLaw μ)
    (hp : RepresentsCompactMoments μ K) : Exterior g η d μ L (fun _ => 1) := by
  refine h.exterior hm (memLp_const _) ?_
  intro k c f hf
  have hh (i : Fin k) : HasCompactSupport ⇑(f (c i)) :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (hf _)
  simpa only [mixedMoment,mul_one] using (hp k c (fun i => f (c i)) hh).2.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial
end
