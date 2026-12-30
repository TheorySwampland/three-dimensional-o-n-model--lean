module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Leg.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Smooth.Cluster.Pair
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Response.Far.Bound

/-! The smooth kernel of one more label near a given one is a finite sum over output
levels up to a bounded rest, uniformly on compact sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

open UniqueCFT.Rigidity.Profile (Vector)
open UniqueCFT.Rigidity.Ward (pairAt)
open Smooth (Available Label Region separated positions columnLabel output outputKernel kernel Grid.point Grid.snap pairSite)

variable {q : ℕ} {T e : ℝ}

theorem output_moving (h : Available s) (V : Spectrum s T) (j : Band.EnergyIndex v T e)
    (P : Fin 2 → Label s) {z : Vector} (hz : z ≠ 0) {y : ℕ → Site}
    (hy : Tendsto (fun n => Grid.point (width m) n (y n)) atTop (𝓝 z)) :
    Settles (fun n => output a M V j P n (pairSite (y n))) (outputKernel a M V j P (pairAt z)) := by
  intro L
  have hb : 1 < width m := by exact_mod_cast Smooth.base_one v
  have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
  let η := ‖z‖/2
  have hη : 0 < η := half_pos hr
  let Λ := ‖z‖+1
  obtain ⟨C,hC,h₁⟩ := Smooth.output_rapid a M V h j P L (band_compact η Λ) (band_separated hη Λ) 1
  have hc : ContinuousAt (fun x => L (outputKernel a M V j P (pairAt x))) z :=
    ((Smooth.output_smooth a M V h j P L).continuousOn.comp pair_continuous.continuousOn
      (s := {x : Vector | x ≠ 0}) fun x hx => pair_region hx).continuousAt (isOpen_ne.mem_nhds hz)
  have h₂ := hc.tendsto.comp hy
  have h₃ : Tendsto (fun n => C*(Smooth.Grid.mesh (width m) n)^1) atTop (𝓝 0) := by
    have := (Smooth.Grid.tendsto_mesh hb).const_mul C
    simpa only [pow_one,mul_zero] using this
  refine h₂.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ h₃)
  have hball := hy.norm
  filter_upwards [h₁,hball.eventually_const_le (half_lt_self hr),
    hball.eventually_le_const (lt_add_one ‖z‖)] with n hn h₄ h₅
  have h₆ := hn (pairSite (y n)) (by rw [point_pair]; exact ⟨_,⟨h₄,h₅⟩,rfl⟩)
  rw [point_pair] at h₆
  exact h₆

private theorem snap_step (n : ℕ) (x z : Vector) :
    ‖Grid.point (width m) n (Grid.snap (width m) n (x+z)-Grid.snap (width m) n x)-z‖ ≤ 2*(b⁻¹)^n := by
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have h₁ := Smooth.Grid.point_snap_dist hw n (x+z)
  have h₂ := Smooth.Grid.point_snap_dist hw n x
  have he : Grid.point (width m) n (Grid.snap (width m) n (x+z)-Grid.snap (width m) n x)-z =
      (Grid.point (width m) n (Grid.snap (width m) n (x+z))-(x+z))-
        (Grid.point (width m) n (Grid.snap (width m) n x)-x) := by
    funext k
    simp only [Grid.point,Pi.sub_apply,Pi.add_apply,Int.cast_sub,sub_div]
    ring
  have hm : Smooth.Grid.mesh (width m) n = (b⁻¹)^n := by rw [Smooth.Grid.mesh,inv_pow]
  rw [dist_eq_norm,hm] at h₁ h₂
  rw [he,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)

/-- The output levels of a pair in one slot of a kernel. -/
def pairExpansion (V : Spectrum s T) (P : Fin (q+1) → Label s) (W : Label s) (i : Fin (q+1))
    (x : Region (q+1)) (z : Vector) : B :=
  ∑ e ∈ Band.levels v T, ∑ j : Band.EnergyIndex v T e, outputKernel a M V j ![P i,W] (pairAt z)*
    kernel a M (Function.update P i (columnLabel V e j)) x

theorem kernel_expansion (h : Available s) (P : Fin (q+1) → Label s) (W : Label s) (i : Fin (q+1))
    (L : Dual ℝ B) {K : Set (Region (q+1))} (hK : IsCompact K) (hd : K ⊆ separated (q+1)) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ V : Spectrum s T, ∃ ε > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ x ∈ K, ∀ z : Vector,
      0 < ‖z‖ → ‖z‖ < ε → front (positions x i+z) x ∈ separated (q+1+1) ∧
        |L (kernel a M (Fin.cons W P) (front (positions x i+z) x))-
          L (pairExpansion a M V P W i x z)| ≤ C := by
  have hb := Smooth.base_one v
  have hb₂ : (2:ℝ) ≤ b := v.wide.le
  have hb₀ := zero_lt_one.trans hb
  have hw : 0 < width m := Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  have hw₁ : 1 < width m := by exact_mod_cast hb
  obtain ⟨K',hK',hKK,hd'⟩ := exists_compact_between hK Smooth.open_separated hd
  obtain ⟨d,R₀,hgeom⟩ := Smooth.depth (one_lt_two.trans v.wide) hK' hd'
  let K₀ := max |R₀| (2*b+2)
  have hK₀ : 0 ≤ K₀ := (abs_nonneg _).trans (le_max_left _ _)
  obtain ⟨T₀,h₀⟩ := Smooth.pair_expansion a M h P W i hK₀ d 0 L
  refine ⟨T₀,fun T hT V => ?_⟩
  obtain ⟨C,hC,N,hN⟩ := h₀ T hT V
  let ε := (b⁻¹)^(d+N+1)
  have hε : 0 < ε := by positivity
  refine ⟨ε,hε,C,hC,fun x hx z hz hzε => ?_⟩
  have hsnap : ∀ᶠ n in atTop, Grid.point (width m) n (Grid.snap (width m) n x) ∈ K' :=
    (Smooth.Grid.point_snap_tendsto hw₁ x).eventually (mem_interior_iff_mem_nhds.mp (hKK hx))
  let Y (n : ℕ) := Smooth.sites (Grid.snap (width m) n x)
  let y (n : ℕ) : Site := Grid.snap (width m) n (positions x i+z)-Grid.snap (width m) n (positions x i)
  have hyY (n : ℕ) : Y n i+y n = Grid.snap (width m) n (positions x i+z) := add_sub_cancel _ _
  have hsep : ∀ k, k ≠ i → (b⁻¹)^d ≤ ‖positions x i-positions x k‖ := by
    intro k hk
    have ht : Tendsto (fun n => ‖Grid.point (width m) n (Y n i)-Grid.point (width m) n (Y n k)‖) atTop
        (𝓝 ‖positions x i-positions x k‖) :=
      ((Smooth.Grid.point_snap_tendsto hw₁ (positions x i)).sub
        (Smooth.Grid.point_snap_tendsto hw₁ (positions x k))).norm
    refine ge_of_tendsto ht ?_
    filter_upwards [hsnap,eventually_ge_atTop d] with n hn hdn
    have h₁ := (hgeom n hdn _ hn).2 i k hk.symm
    have h₂ := Smooth.Grid.point_dist hw n (Y n i) (Y n k)
    rw [dist_eq_norm] at h₂
    rw [h₂,Smooth.Grid.mesh]
    calc
      (b⁻¹)^d = (b^n)⁻¹*b^(n-d) := by
        rw [inv_pow,pow_sub₀ b hb₀.ne' hdn]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hεd : ε < (b⁻¹)^d := pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb) (by omega)
  have hfront : front (positions x i+z) x ∈ separated (q+1+1) := by
    refine front_separated (hd hx) fun k hk => ?_
    by_cases hki : k = i
    · subst k
      exact (norm_pos_iff.mp hz) (add_eq_left.mp hk)
    · have h₁ := hsep k hki
      have h₂ : positions x i-positions x k = -z := by rw [← hk]; abel
      rw [h₂,norm_neg] at h₁
      exact absurd (hzε.trans hεd) (not_lt_of_ge h₁)
  refine ⟨hfront,?_⟩
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (x := 2/‖z‖) (y := b) (by
    rw [one_le_div hz]
    have : ε ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hb.le)
    linarith) hb
  let l := k+1
  have hl : d+N ≤ k := by
    by_contra hc
    have h₁ : b^(k+1) ≤ b^(d+N) := pow_le_pow_right₀ hb.le (by omega)
    have h₂ : 2/‖z‖ < b^(d+N) := hk'.trans_le h₁
    rw [div_lt_iff₀ hz] at h₂
    have h₃ : b^(d+N)*‖z‖ < 1 := by
      have h₄ : b^(d+N)*ε ≤ 1 := by
        change b^(d+N)*(b⁻¹)^(d+N+1) ≤ 1
        rw [pow_succ,← mul_assoc,← mul_pow,mul_inv_cancel₀ hb₀.ne',one_pow,one_mul]
        exact inv_le_one_of_one_le₀ hb.le
      exact (mul_lt_mul_of_pos_left hzε (by positivity)).trans_le h₄
    linarith
  have hzl : 2*(b⁻¹)^l ≤ ‖z‖ := by
    rw [div_lt_iff₀ hz] at hk'
    rw [inv_pow]
    exact (mul_inv_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hk'.le)
  have hzu : ‖z‖ ≤ 2*b*(b⁻¹)^l := by
    rw [le_div_iff₀ hz] at hk
    have h₁ : 2*b*(b⁻¹)^l = 2*(b^k)⁻¹ := by
      dsimp only [l]
      rw [pow_succ,inv_pow]
      field_simp
    rw [h₁]
    exact (le_mul_inv_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hk)
  have hstep (n : ℕ) := snap_step (m := m) n (positions x i) z
  have hyz : Tendsto (fun n => Grid.point (width m) n (y n)) atTop (𝓝 z) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hstep ?_)
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hb₀.le)
      (inv_lt_one_of_one_lt₀ hb)).const_mul 2
    rwa [mul_zero] at this
  have hleft : Tendsto (fun n => L (Product.joint a M (Fin.cons (W.input n) (Smooth.batch P n) :
      Fin (q+1+1) → Test) (Fin.cons (Y n i+y n) (Y n)))) atTop
        (𝓝 (L (kernel a M (Fin.cons W P) (front (positions x i+z) x)))) := by
    refine (Smooth.kernel_tendsto a M h (Fin.cons W P) L hfront).congr fun n => ?_
    rw [Smooth.gridRead]
    congr 2
    · funext k
      exact Fin.cases rfl (fun k => rfl) k
    · rw [hyY]
      funext k
      exact Fin.cases rfl (fun k => rfl) k
  have hright : Tendsto (fun n => L (Smooth.pairSum a M V P W i n (y n) (Y n))) atTop
      (𝓝 (L (pairExpansion a M V P W i x z))) := by
    let _ := Letter.Scalar.finite_ring a.drift M
    refine (Settles.sum (J := Band.levels v T) fun e _ => Settles.sum (J := univ) fun j _ =>
      (output_moving a M h V j ![P i,W] (norm_pos_iff.mp hz) hyz).mul
        (g := fun n => Product.joint a M (Smooth.batch (Function.update P i (columnLabel V e j)) n) (Y n))
          fun L' => Smooth.kernel_tendsto a M h _ L' (hd hx)) L
  refine le_of_tendsto (hleft.sub hright).abs ?_
  filter_upwards [hsnap,eventually_ge_atTop (l+d+1)] with n hn hln
  obtain ⟨h₁,h₂⟩ := hgeom n (by omega) _ hn
  have hn₁ : ‖y n‖ = b^n*‖Grid.point (width m) n (y n)‖ := by
    rw [norm_point]
    field_simp
  have hpow : b^n*(b⁻¹)^l = b^(n-l) := by
    rw [pow_sub₀ b hb₀.ne' (show l ≤ n by omega),inv_pow]
  have hnn : b^n*(b⁻¹)^n = 1 := by rw [← mul_pow,mul_inv_cancel₀ hb₀.ne',one_pow]
  have h₂b : 2 ≤ b^(n-l) := hb₂.trans (le_self_pow₀ hb.le (by omega))
  have h₃ := norm_sub_norm_le z (Grid.point (width m) n (y n))
  have h₄ := norm_sub_norm_le (Grid.point (width m) n (y n)) z
  rw [norm_sub_rev] at h₃
  have h₅ := hstep n
  have hlow : b^(n-l) ≤ ‖y n‖ := by
    have h₆ : 2*(b⁻¹)^l-2*(b⁻¹)^n ≤ ‖Grid.point (width m) n (y n)‖ := by linarith
    have h₇ := mul_le_mul_of_nonneg_left h₆ (pow_nonneg hb₀.le n)
    rw [← hn₁,mul_sub,mul_left_comm,hpow,mul_left_comm,hnn] at h₇
    linarith
  have hupp : ‖y n‖ ≤ K₀*b^(n-l) := by
    have h₆ : ‖Grid.point (width m) n (y n)‖ ≤ 2*b*(b⁻¹)^l+2*(b⁻¹)^n := by linarith
    have h₇ := mul_le_mul_of_nonneg_left h₆ (pow_nonneg hb₀.le n)
    rw [← hn₁,mul_add,mul_left_comm,hpow,mul_left_comm,hnn] at h₇
    refine h₇.trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right |R₀| _) (by positivity)))
    linarith
  have h₆ := hN n (n-l) (n-d) (by omega) (by omega) (Y n) (y n)
    (fun k => (h₁ k).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_max_left _ _))
      (by positivity))) h₂ hupp (.inl hlow)
  rwa [pow_zero,inv_one,one_pow,mul_one] at h₆

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Response
end
