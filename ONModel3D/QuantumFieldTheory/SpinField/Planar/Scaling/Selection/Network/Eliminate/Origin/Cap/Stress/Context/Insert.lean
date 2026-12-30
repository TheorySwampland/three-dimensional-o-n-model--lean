module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Pair
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The tables of energy three inserted into a word of the cluster law. The
limit of small scales is the matrix element of the low part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Space Eigen Good UnitRadius flow magnify external magnify_injective)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_formula has_scale gap_above)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology RealInnerProductSpace Matrix

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

/-- The states of the tables converge to the low part. -/
theorem scaled_state (s : System Q Δ) {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    {W : Table} (hW : W ∈ Clean (Inner 0 1))
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v) :
    Tendsto (fun e => Table.state (normalizedKernel Q) Δ (scaled Δ e W)) (𝓝[>] 0) (𝓝 v) := by
  obtain ⟨δ,hδ,_,hgap⟩ := gap_above s.geometry.conformal s.geometry.bounded (s.finite 4)
  let x := Table.state (normalizedKernel Q) Δ W
  have hlim : Tendsto (fun e : ℝ => e^δ*(2*‖x‖)) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 δ (Or.inr hδ.le)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))).mul_const (2*‖x‖)
    rwa [Real.zero_rpow hδ.ne',zero_mul] at this
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with e he
  have hu : UnitRadius e := ⟨he.1,he.2.le⟩
  have hp : 0 < e^(3:ℝ) := Real.rpow_pos_of_pos he.1 _
  have h₁ : Table.state (normalizedKernel Q) Δ (scaled Δ e W) - v = (e^(3:ℝ))⁻¹ •
      (flow (magneticExtension (normalizedKernel Q)) Δ e x - e^(3:ℝ) • v) := by
    rw [scaled,map_smul,state_stretch s.geometry.conformal s.geometry.bounded hu hW,smul_sub,
      inv_smul_smul₀ hp.ne']
  rw [h₁,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,inv_mul_le_iff₀ hp]
  refine (high_flow s hδ hgap hv hx hu).trans (le_of_eq ?_)
  rw [Real.rpow_add he.1]
  ring

theorem sphere_monic (l : Fin n → Fin 2) (z : Config 2 n) :
    act Δ (sphere 0 1 one_pos) (monic l z) =
      (∏ k, (sphere 0 1 one_pos).weight (z k)^Δ) • monic l (inversion ∘ z) := by
  rw [act,push_monic]
  congr 2
  funext k
  change (0 : Point 2) + (1:ℝ)^2 • (1 : Planar.Stress.Tensor) *ᵥ inversion (z k - 0) = inversion (z k)
  rw [zero_add,one_pow,one_smul,Matrix.one_mulVec,sub_zero]

/-- One stress entry beside separate fields. -/
theorem insert_word (s : System Q Δ) {v : space Q Δ} (hv : Eigen (magneticExtension (normalizedKernel Q)) Δ 3 v)
    {W : Table} (hW : W ∈ Clean (Inner 0 unit))
    (hx : cut s.geometry.conformal s.geometry.bounded 3 (Table.state (normalizedKernel Q) Δ W) = v)
    (l : Fin n → Fin 2) {y : Point 2} {x : Config 2 n} (hd : Function.Injective (Fin.cons y x : Config 2 (n+1))) :
    Tendsto (fun e => value (normalizedKernel Q) (place y (scaled Δ e W) * monic l x)) (𝓝[>] 0)
      (𝓝 (evaluate (magneticExtension (normalizedKernel Q)) Δ l y x v)) := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  have hu := unit_pos
  have hu₁ : unit ≤ 1 := by unfold unit; norm_num
  obtain ⟨r,hr,he⟩ := has_scale hd
  have hinj := (Fin.cons_injective_iff.mp hd).2
  let z : Config 2 n := magnify r (y,x)
  let w : Config 2 n := inversion ∘ z
  have hz (i) : z i = r • (x i - y) := rfl
  have hzi : Function.Injective z := magnify_injective (p := (y,x)) hr hinj
  have hw : Good w := (external l hzi he).good
  let u : Config 2 n := fun i => x i - y
  have hui : Function.Injective u := fun i j h => hinj (sub_left_injective h)
  let c := ∏ k, (sphere 0 1 one_pos).weight (z k)^Δ
  have hcs : c = Planar.Stress.Insertion.Radial.size Δ w := by
    refine Finset.prod_congr rfl fun k _ => ?_
    change ((1:ℝ)^2/radius (z k - 0)^2)^Δ = radius (inversion (z k))^(2*Δ)
    have h₁ : z k ≠ 0 := fun h => by
      have := he k
      change 1 < radius (z k) at this
      rw [h] at this
      simp [radius] at this
      linarith only [this]
    have h₂ : radius (inversion (z k)) = (radius (z k))⁻¹ := UniqueCFT.Kelvin.radius_inv h₁
    have h₃ : 0 ≤ (radius (z k))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    rw [sub_zero,h₂,one_pow,one_div,← inv_pow,Real.rpow_mul h₃,Real.rpow_two]
  have hlow := (scaled_state s hv (clean_mono (inner_mono hu₁) hW) hx).comp (f := fun e : ℝ => r*e) (x := 𝓝[>] 0) (by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have := (tendsto_id.const_mul r : Tendsto (fun e : ℝ => r*e) (𝓝 0) _).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [mul_zero] at this
    · filter_upwards [self_mem_nhdsWithin] with e he using mul_pos hr he)
  have hlim : Tendsto (fun e => r^((n:ℝ)*Δ+3) * (Planar.Stress.Insertion.Radial.size Δ w *
      ⟪Table.state (normalizedKernel Q) Δ (scaled Δ (r*e) W),
        Planar.Stress.Insertion.Radial.state (magneticExtension (normalizedKernel Q)) Δ l w⟫)) (𝓝[>] 0)
      (𝓝 (evaluate (magneticExtension (normalizedKernel Q)) Δ l y x v)) := by
    rw [evaluate_formula hc hb hv l (p := (y,x)) hd hr he]
    exact ((hlow.inner tendsto_const_nhds).const_mul _).const_mul _
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < r⁻¹ by positivity)] with e hee
  have hre : r*e < 1 := by
    have := mul_lt_mul_of_pos_left hee.2 hr
    rwa [mul_inv_cancel₀ hr.ne'] at this
  have hrep : 0 < r*e := mul_pos hr hee.1
  let P := scaled Δ e W
  have hP : P ∈ Clean (Inner 0 (e*unit)) := clean_scaled hee.1 hW
  have hmon : monic l u ∈ Clean (Set.range u) := clean_monic l hui fun k => ⟨k,rfl⟩
  have hdis : Disjoint (Inner (0 : Point 2) (e*unit)) (Set.range u) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨k,rfl⟩
    have h₁ := hx.2
    have h₂ : 1 < r * radius (u k) := by
      have := he k
      change 1 < radius (r • (x k - y)) at this
      rwa [Planar.Stress.Geometry.radius_smul hr.le] at this
    rw [sub_zero] at h₁
    have h₃ := mul_lt_mul_of_pos_left h₁ hr
    have h₄ := mul_le_of_le_one_right hrep.le hu₁
    linarith only [h₂,h₃,h₄,hre]
  have hprod : P * monic l u ∈ Clean (Inner 0 (e*unit) ∪ Set.range u) := clean_mul hP hmon hdis
  have h₁ : place y P * monic l x = place y (P * monic l u) := by
    have h₂ : place y (monic l u) = monic l x := by
      rw [place,push_monic,Finset.prod_const_one,one_smul]
      congr 1
      funext k
      exact sub_add_cancel (x k) y
    rw [map_mul,h₂]
  have h₂ : value (normalizedKernel Q) (place y (P * monic l u)) = value (normalizedKernel Q) (P * monic l u) := by
    have h₃ := value_isometry hc 1 (by simp) y hprod
    have h₄ : place y (P * monic l u) = push (fun x => (1 : Planar.Stress.Tensor).mulVec x + y) (fun _ => 1) (P * monic l u) := by
      rw [place]
      simp only [Matrix.one_mulVec]
    rw [h₄]
    exact h₃
  have h₃ : stretch Δ r (P * monic l u) = (r^(3:ℝ) * r^((n:ℝ)*Δ)) • (scaled Δ (r*e) W * monic l z) := by
    have h₄ : stretch Δ r (monic l u) = r^((n:ℝ)*Δ) • monic l z := by
      rw [stretch,push_monic,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.rpow_natCast,
        ← Real.rpow_mul hr.le,mul_comm Δ]
      rfl
    rw [map_mul,stretch_scaled hr hee.1,h₄,smul_mul_smul_comm]
  have hSin : scaled Δ (r*e) W ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by
    have := mul_le_of_le_one_right hrep.le hu₁
    linarith only [this,hre])) (clean_scaled hrep hW)
  have hout : monic l z ∈ Clean (Set.range z) := clean_monic l hzi fun k => ⟨k,rfl⟩
  have hne : ∀ q ∈ Set.range z, q ≠ 0 := by
    rintro _ ⟨k,rfl⟩ h
    have := he k
    change 1 < radius (z k) at this
    rw [h] at this
    simp [radius] at this
    linarith only [this]
  have h₄ : monic l z = c • act Δ (sphere 0 1 one_pos) (monic l w) := by
    rw [← map_smul,← sphere_monic,act_twice one_pos hne hout]
  have hwin : monic l w ∈ Clean (Inner 0 1) := clean_monic l hw.1 fun k => ⟨hw.2.1 k,by
    rw [sub_zero]
    exact hw.2.2 k⟩
  change _ = value (normalizedKernel Q) (place y P * monic l x)
  rw [h₁,h₂,← value_stretch hc hr hprod,h₃,map_smul,h₄,mul_smul_comm,map_smul,mul_comm (scaled Δ (r*e) W),
    ← inner_state hc hwin hSin,state_monic s l hw,hcs,real_inner_comm,Real.rpow_add hr]
  simp only [smul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
