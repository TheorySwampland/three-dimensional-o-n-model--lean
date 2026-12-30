module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lowering
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Saturation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A small translation of a table raises its energy. If the low part has
energy three, then the difference has no component below energy four, and the
component of energy four is the derivative of the low part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius Space Band Eigen Word Good Lowers Primary translation step_state
  state vector lift flow band_lowers band_lower band_mono raised raised_lift exists_regular displacement
  displacement_zero transverse_bound dense_lift flow_lift lift_shrink P₀ inner_lift_ext angles)
open Stress.Visible.Spin (Family Covariant)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut cut_mem)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ p : ℝ}

/-- No vector has a negative energy. -/
theorem band_negative (s : System Q Δ) {z : space Q Δ} (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ p)
    (hp : p < 0) : z = 0 := by
  by_contra hn
  have h₀ : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have hu : UnitRadius (1/2 : ℝ) := by constructor <;> norm_num
  have h₁ := band_lower s.geometry.conformal s.geometry.bounded hz hu
  have h₂ := Stress.Insertion.Radial.flow_contract s.geometry.conformal s.geometry.bounded hu z
  have h₃ : (1/2 : ℝ)^(-p) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (1/2)^(-p)))
  exact absurd (mul_lt_mul_of_pos_right h₃ h₀) (not_lt.mpr (by rwa [one_mul]))

/-- Different energies are orthogonal. -/
theorem eigen_perp (s : System Q Δ) {v z : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ p) (hp : p < 3) : ⟪v,z⟫ = 0 := by
  let G := magneticExtension (normalizedKernel Q)
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  let _ : CompleteSpace ↥(Band G Δ p) := (Thermal.Infrared.Spin.closed_band hc hb p).completeSpace_coe
  let w := cut hc hb p v
  have hw : w ∈ Band G Δ p := cut_mem hc hb p v
  have hu : UnitRadius (1/2 : ℝ) := by constructor <;> norm_num
  have h₁ : flow G Δ (1/2) w = (1/2 : ℝ)^(3:ℝ) • w := by
    rw [← cut_flow hc hb hu,hv _ hu,map_smul]
  have h₂ := band_lower hc hb hw hu
  rw [h₁,norm_smul,Real.norm_of_nonneg (by positivity)] at h₂
  have h₃ : (1/2 : ℝ)^(-p+3) < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith)
  rw [← mul_assoc,← Real.rpow_add (by norm_num : (0:ℝ) < 1/2)] at h₂
  have h₄ : w = 0 := by
    by_contra hn
    have h₀ : 0 < ‖w‖ := norm_pos_iff.mpr hn
    exact absurd (mul_lt_mul_of_pos_right h₃ h₀) (not_lt.mpr (by rwa [one_mul]))
  have h₅ : ⟪v - w,z⟫ = 0 := by
    have h₆ := Submodule.sub_starProjection_mem_orthogonal (K := Band G Δ p) v
    rw [real_inner_comm]
    exact h₆ z hz
  rw [h₄,sub_zero] at h₅
  exact h₅

theorem state_monic (s : System Q Δ) {n : ℕ} (l : Fin n → Fin 2) {x : Config 2 n} (hx : Good x) :
    Table.state (normalizedKernel Q) Δ (monic l x) = state (magneticExtension (normalizedKernel Q)) Δ l x := by
  obtain ⟨w,e,hw,hi,he⟩ := monic_word l hx.1
  rw [hw,← state_enum s.geometry.conformal (e := e) (fun v hv => ?_) hi]
  · simp only [he]
  · obtain ⟨k,hk⟩ := e.surjective ⟨v,hv⟩
    have := he k
    rw [hk] at this
    change v = _ at this
    rw [this]
    refine ⟨hx.2.1 k,?_⟩
    rw [sub_zero]
    exact hx.2.2 k

/-- The points of a table stay in the punctured ball under small shifts. -/
def Free (κ r : ℝ) (i : Fin 3) (V : Set (Point 2)) : Prop :=
  ∀ x ∈ V, ∀ t ∈ Set.Icc 0 κ, x + t • axis i ∈ Inner (0 : Point 2) r

/-- The shift of a table along one axis. -/
def slide (i : Fin 3) (t : ℝ) : Table →ₐ[ℝ] Table := push (fun x => x + t • axis i) fun _ => 1

theorem slide_deriv (s : System Q Δ) {W : Table} {V : Set (Point 2)} (hW : W ∈ Clean V) {κ : ℝ} {i : Fin 3}
    (hV : Free κ 1 i V) {z y : space Q Δ}
    (hy : Lowers i z y) {t : ℝ} (ht : t ∈ Set.Icc 0 κ) :
    HasDerivAt (fun t => ⟪Table.state (normalizedKernel Q) Δ (slide i t W),z⟫)
      ⟪Table.state (normalizedKernel Q) Δ (slide i t W),y⟫ t := by
  let G := magneticExtension (normalizedKernel Q)
  refine clean_induction (p := fun W => HasDerivAt
    (fun t => ⟪Table.state (normalizedKernel Q) Δ (slide i t W),z⟫)
      ⟪Table.state (normalizedKernel Q) Δ (slide i t W),y⟫ t) hW (fun w hw hi => ?_) ?_
    (fun S T hS hT => ?_) (fun a T hT => ?_)
  · let n := w.card
    let l : Fin n → Fin 2 := fun k => (w.equivFin.symm k).val.1
    let x : Config 2 n := fun k => (w.equivFin.symm k).val.2
    have hx : Function.Injective x := fun j k h =>
      w.equivFin.symm.injective (Subtype.ext (hi (w.equivFin.symm j).property (w.equivFin.symm k).property h))
    have hword : Table.word w = monic l x := by
      rw [Table.word,monic]
      exact (Finset.prod_coe_sort w (fun v => (MvPolynomial.X v : Table))).symm.trans
        (Fintype.prod_equiv w.equivFin.symm _ _ fun k => rfl).symm
    have hslide (t : ℝ) : slide i t (Table.word w) = monic l (Stress.Insertion.Radial.step x i t) := by
      rw [hword,slide,push_monic,Finset.prod_const_one,one_smul]
      rfl
    have hgood : Good (Stress.Insertion.Radial.step x i t) := by
      have h₁ (k : Fin n) := hV _ (hw _ (w.equivFin.symm k).property) t ht
      refine ⟨fun j k h => hx (add_right_cancel h),fun k => (h₁ k).1,fun k => ?_⟩
      have := (h₁ k).2
      rwa [sub_zero] at this
    have hopen : ∀ᶠ r in 𝓝 t, Good (Stress.Insertion.Radial.step x i r) := by
      have hc : Continuous fun r => Stress.Insertion.Radial.step x i r := by unfold Stress.Insertion.Radial.step; fun_prop
      exact hc.continuousAt.eventually ((Stress.Insertion.Radial.good_open n).eventually_mem hgood)
    have hd : HasDerivAt (fun r => Stress.Insertion.Radial.state G Δ l (Stress.Insertion.Radial.step x i r))
        (Stress.Insertion.Radial.P G Δ l (Stress.Insertion.Radial.step x i t) i) t := by
      have h₁ := step_state (Δ := Δ) s.geometry.conformal l hgood i
      have h₂ : (fun r => Stress.Insertion.Radial.state G Δ l (Stress.Insertion.Radial.step x i r)) = fun r =>
          Stress.Insertion.Radial.state G Δ l (Stress.Insertion.Radial.step (Stress.Insertion.Radial.step x i t) i (r - t)) := by
        funext r
        congr 1
        unfold Stress.Insertion.Radial.step
        rw [add_assoc,← add_smul,add_sub_cancel]
      rw [h₂]
      exact HasDerivAt.comp_sub_const t t (by rwa [sub_self])
    have h₃ := hd.inner ℝ (hasDerivAt_const t z)
    rw [inner_zero_right,zero_add] at h₃
    have h₄ : ⟪Stress.Insertion.Radial.P G Δ l (Stress.Insertion.Radial.step x i t) i,z⟫ =
        ⟪Table.state (normalizedKernel Q) Δ (slide i t (Table.word w)),y⟫ := by
      rw [hslide,state_monic s l hgood,real_inner_comm,real_inner_comm y]
      have h₅ := hy.vector (hgood.word l)
      rw [Stress.Insertion.Radial.vector_eq_state] at h₅
      exact h₅.symm
    rw [← h₄]
    refine h₃.congr_of_eventuallyEq (hopen.mono fun r hr => ?_)
    dsimp only
    rw [hslide,state_monic s l hr]
  · simp only [map_zero,inner_zero_left]
    exact hasDerivAt_const _ _
  · simp only [map_add,inner_add_left]
    exact hS.add hT
  · simp only [map_smul,real_inner_smul_left]
    exact hT.const_mul a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
