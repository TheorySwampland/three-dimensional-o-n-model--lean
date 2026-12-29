module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law.Rough
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Pair.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Contract
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The report tensor of vanishing width may be replaced by the tensor of a
fixed small width. The error in the paired strain is a positive power
of that width, uniformly on fine lattices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law

open Critical hiding cell
open NonGaussian MeasureTheory QFTInfra.Foundation Filter
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh
open Response (mesh mesh_val)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Common.Stokes
open Selection.Observation.Estimate.Ward.Detector (point)
open scoped Topology
open Stress.Fixed (prediction_add_le dependsOn_box_mono prediction_nonneg)
open Selection.Observation.Estimate.Ward.Radial (cell)
open Stress.Fixed (contraction)
open Selection.Observation.Estimate.Discrete (Raw)
open Selection.Observation.Estimate.Discrete.Change

variable {ν : Grid.Law} {α κ A d ε ρ K C γ c H p : ℝ} {j k m : ℕ}
    {W : Grid.Window} {Y : Grid.Marks}

/-- A bounded tensor which depends only on spins in the box `L`. -/
structure Local (U : Raw) (L : ℕ) : Prop where
  bounded : ∀ i j, IsBoundedObservable (fun σ => U σ i j)
  depends : ∀ i j, DependsOn (fun σ => U σ i j) (box L : Set Site)

theorem Local.sub {U V : Raw} {L : ℕ} (hu : Local U L) (hv : Local V L) : Local (U-V) L :=
  ⟨fun i j => (hu.bounded i j).sub (hv.bounded i j),
    fun i j _ _ h => congrArg₂ (·-·) (hu.depends i j h) (hv.depends i j h)⟩

theorem Local.contract {U : Raw} {L : ℕ} (hu : Local U L) (B : Potential) (n : ℕ) (a : Site) :
    IsBoundedObservable (cell U B n a) ∧
      DependsOn (cell U B n a) (box L : Set Site) := by
  let T := Stress.strain (velocity B) (point (mesh n) a)
  let F (i j : Fin 3) : Observable := T i j • (fun ω => U ω i j)
  have he : cell U B n a = ∑ i, ∑ j, F i j := by
    funext ω
    simp only [cell,contraction,F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,T]
  refine ⟨?_,fun σ τ h => ?_⟩
  · rw [he]
    exact IsBoundedObservable.finsetSum _ (fun i => IsBoundedObservable.finsetSum _
      (fun j => (hu.bounded i j).smul _) _) _
  · simp only [cell,contraction]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (_ * ·) (hu.depends i j h)

theorem sample_local (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (Y : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hp : Parameters α κ) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ n : ℕ in atTop,
      Local (Mesh.sample (Grid.Net.reading W ν Y k) (reportScale α κ) A n) ⌊ρ*n⌋₊ := by
  filter_upwards [scales hp hA,reach_fits hp hA hρ 1] with n s hr
  have hv := net_translates hν W Y hk s.length s.depth
  rw [one_mul] at hr
  exact ⟨fun i j => (hv.original i j).bounded,
    fun i j => dependsOn_box_mono hr (hv.original i j).support⟩

theorem width_local (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (Y : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hρ : 0 < ρ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      Local (atWidth (Grid.Net.reading W ν Y k) A n ε) ⌊ρ*n⌋₊ := by
  have hw := (Response.Coarse.width_tends A).const_mul 206
  rw [mul_zero] at hw
  filter_upwards [Response.Root.coarse_scale hA,hw.eventually_le_const (half_pos hρ),
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ge_mem_nhds one_pos)] with ε hs hw hε hε₁
  filter_upwards [hs,half_floor hρ] with n s hn
  have hv := net_translates hν W Y hk s.length s.depth
  let l := radius (fun _ => ε) n
  have hl : l ≤ reportBox n A ε := radius_le (g := fun _ => ε)
    s.depth hε hε₁ (by norm_num : (1:ℝ) ≤ 102)
  have hfit : reportBox n A ε + l ≤ ⌊ρ*n⌋₊ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    have h₁ := (report_bounds s).2
    have h₂ : (l:ℝ) ≤ reportBox n A ε := Nat.cast_le.mpr hl
    have h₃ := mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) n)
    push_cast
    change _ * (ε * depth A ε) * _ ≤ _ at h₃
    unfold Response.Local.width at h₁
    linarith only [h₁,h₂,h₃,hn.2]
  exact ⟨fun i j => (hv.average l i j).bounded,
    fun i j => dependsOn_box_mono hfit (hv.average l i j).support⟩

theorem entries (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) :
    ∃ δ B : ℝ, 0 < δ ∧ 0 < B ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ i j : Fin 3,
      let U := Grid.Net.reading W ν Y k
      (⌊ρ*n⌋₊:ℝ)^3 * prediction (fun σ => (Mesh.sample U (reportScale α κ) A n -
        atWidth U A n ε) σ i j) ⌊ρ*n⌋₊ ≤ B * ε^δ := by
  obtain ⟨δ,B,hδ,hB,hc⟩ := Equator.Rigid.Special.Pair.Width.compare hν hk hA hp hU hr hρ hu
  refine ⟨δ,B+1,hδ,by positivity,?_⟩
  filter_upwards [hc,width_local hν W Y hk hA hρ,self_mem_nhdsWithin] with ε hc hl hε
  have hε' : 0 < ε^δ := Real.rpow_pos_of_pos hε _
  filter_upwards [hc,hl,raw_smooth hν W Y hk hp hA hρ hu hε',scales hp hA] with n hc hl hs s
  intro i j U
  let L := ⌊ρ*n⌋₊
  let S := Mesh.sample U (reportScale α κ) A n
  let V := reading U (reportScale α κ) A n
  let Z := atWidth U A n ε
  have hv := net_translates hν W Y hk s.length s.depth
  have hS (i j) : IsBoundedObservable (fun σ => S σ i j) := (hv.original i j).bounded
  have hV (i j) : IsBoundedObservable (fun σ => V σ i j) := (hv.average _ i j).bounded
  have he : (fun σ => (S - Z) σ i j) = ((fun σ => S σ i j) - (fun σ => V σ i j) : Observable) +
      ((fun σ => V σ i j) - (fun σ => Z σ i j) : Observable) :=
    (sub_add_sub_cancel (fun σ => S σ i j) (fun σ => V σ i j) (fun σ => Z σ i j)).symm
  have h₂ : (L:ℝ)^3 * prediction ((fun σ => V σ i j) - (fun σ => Z σ i j) : Observable) L ≤
      B * ε^δ := by
    refine le_trans ?_ ((bulk_le_total (V - Z) L).trans hc)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      prediction_nonneg _ _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => prediction (fun σ => (V - Z) σ i j) L)
      (fun j _ => prediction_nonneg _ _) (Finset.mem_univ j)
  change (L:ℝ)^3 * prediction (fun σ => (S - Z) σ i j) L ≤ _
  rw [he]
  refine (mul_le_mul_of_nonneg_left (prediction_add_le ((hS i j).sub (hV i j))
    ((hV i j).sub (hl.bounded i j)) L) (by positivity)).trans ?_
  rw [mul_add,add_mul,one_mul,add_comm (B * _)]
  exact add_le_add (hs i j) h₂

theorem measured_sub (hν : IsFreeBoundaryState betaChi ν) {U V : Raw} {L n : ℕ}
    (hu : Local U L) (hv : Local V L) (B : Potential) (R : Finset Site) {Z : Observable}
    (hZ : Continuous Z) :
    measured ν U B n R Z - measured ν V B n R Z = measured ν (U-V) B n R Z := by
  rw [measured,measured,measured,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ := (hu.contract B n a).1.integrable ν
  have h₂ := ((hu.sub hv).contract B n a).1.integrable ν
  have h₃ := (hv.contract B n a).1.integrable ν
  have he : cell U B n a = cell (U-V) B n a + cell V B n a := by
    funext ω
    simp only [cell,contraction,Pi.add_apply,Pi.sub_apply,Matrix.sub_apply,
      ← Finset.sum_add_distrib,mul_sub,sub_add_cancel]
  rw [he,pairing_add hν h₂ h₃ a hZ,add_sub_cancel_right]

/-- The pairing with a tensor of small price is small on every bounded
physical region. -/
theorem measured_bound (hν : IsFreeBoundaryState betaChi ν) (hp : Parameters α κ) (hA : 0 ≤ A)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) (hd : 0 < d) (hK : 0 < K) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      ∀ {N : ℕ} {x : Fin m → Site} {R : Finset Site} {B : Potential} {U : Raw} {D : ℝ},
        0 < N → (N:ℝ)/n ≤ d → R ⊆ box N → Spread ⌊ρ*n⌋₊ x R →
        (∀ i j w, ‖iteratedFDeriv ℝ 2 (B i j) w‖ ≤ K) → Local U ⌊ρ*n⌋₊ →
        (∀ i j, (⌊ρ*n⌋₊:ℝ)^3 * prediction (fun σ => U σ i j) ⌊ρ*n⌋₊ ≤ D) →
        ∀ l : Fin m → Fin 2, |measured ν U B n R (probe z n h l x)| ≤ C * D := by
  obtain ⟨C,hC,hc⟩ := paired hν hp hA hρ hu m
  refine ⟨C * (27*d^3) * (9*(6*K)) * (2/ρ)^3,by positivity,?_⟩
  filter_upwards [hc,half_floor hρ] with n hc hn
  intro h z N x R B U D hN hN' hR hx hB hU hD l
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn.1
  have hL : (0:ℝ) < ⌊ρ*n⌋₊ := lt_of_lt_of_le (by positivity) hn.2
  have hD' : 0 ≤ D := (mul_nonneg (by positivity) (prediction_nonneg _ _)).trans (hD 0 0)
  have one (a) (ha : a ∈ R) : |pairing ν (cell U B n a) a (probe z n h l x)| ≤
      C * ((9*D)*(6*K)/(⌊ρ*n⌋₊:ℝ)^3) := by
    have hs := hU.contract B n a
    refine (hc hx a ha _ hs.1.1 (hs.1.integrable ν) hs.2 l).trans
      (mul_le_mul_of_nonneg_left ?_ hC.le)
    exact contracted U _ (by positivity) (Nat.cast_pos.mp hL)
      (strain_bound B _ (fun i j => hB i j _)) hU.bounded hD
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum one)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  have hcount := root_count hn.1 hN hN' hR
  rw [mesh_val hn.1] at hcount
  have hr : (n:ℝ)/⌊ρ*n⌋₊ ≤ 2/ρ := by
    rw [div_le_div_iff₀ hL hρ]
    linarith only [hn.2]
  calc
    _ = C * ((n:ℝ)⁻¹^3 * R.card) * (9*(6*K)) * ((n:ℝ)/⌊ρ*n⌋₊)^3 * D := by field_simp
    _ ≤ C * (27*d^3) * (9*(6*K)) * (2/ρ)^3 * D := by gcongr

theorem frozen (hν : IsFreeBoundaryState betaChi ν)
    (hk : 4 ≤ (k:ℝ)) (hA : 0 ≤ A) (hp : Parameters α κ)
    (hU : Uniform ν (Grid.Net.reading W ν Y k) A C γ c H p)
    (hr : VaryRoot ν (Grid.Net.reading W ν Y k) α κ A C γ c H p)
    (hρ : 0 < ρ) (hu : ρ ≤ 1) (hd : 0 < d) (hK : 0 < K) (m : ℕ) :
    ∃ δ D : ℝ, 0 < δ ∧ 0 < D ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let z := varianceUnit ν (Threshold.twoPoint_nonneg hν)
      let U := Grid.Net.reading W ν Y k
      ∀ {N : ℕ} {x : Fin m → Site} {R : Finset Site} {B : Potential},
        0 < N → (N:ℝ)/n ≤ d → R ⊆ box N → Spread ⌊ρ*n⌋₊ x R →
        (∀ i j w, ‖iteratedFDeriv ℝ 2 (B i j) w‖ ≤ K) → ∀ l : Fin m → Fin 2,
        |measured ν (Mesh.sample U (reportScale α κ) A n) B n R (probe z n h l x) -
          measured ν (atWidth U A n ε) B n R (probe z n h l x)| ≤ D * ε^δ := by
  obtain ⟨δ,B,hδ,hB,he⟩ := entries hν hk hA hp hU hr hρ hu
  obtain ⟨D,hD,hm⟩ := measured_bound hν hp hA hρ hu hd hK m
  refine ⟨δ,D*B,hδ,by positivity,?_⟩
  filter_upwards [he,width_local hν W Y hk hA hρ] with ε he hw
  filter_upwards [he,hw,hm,sample_local hν W Y hk hp hA hρ] with n he hw hm hs
  intro h z U N x R B hN hN' hR hx hB' l
  rw [measured_sub hν hs hw B R (continuous_probe z n h l x),mul_assoc]
  exact hm hN hN' hR hx hB' (hs.sub hw) he l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Law
end
