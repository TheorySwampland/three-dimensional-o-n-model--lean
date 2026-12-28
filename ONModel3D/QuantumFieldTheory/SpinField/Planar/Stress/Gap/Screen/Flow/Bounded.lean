module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Truncate

/-!
# Uniform wall estimates from the one-bond mirror
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


theorem initial (N : ℕ) : ∃ V : ℝ, 0 < V ∧ ∀ r : ℕ, 0 < r → r ≤ N → SquareAt V r := by
  choose m hm using fun i : Fin 3 => (atom_local i).bounded.2
  obtain ⟨D,hD⟩ := (Set.finite_range m).bddAbove
  have h (i : Fin 3) (σ : SpinConfiguration 2) : |atom i σ| ≤ D :=
    (hm i σ).trans (hD (Set.mem_range_self i))
  have h₀ : 0 ≤ D := (abs_nonneg _).trans (h 0 (exterior 0))
  let U := ((box N).card:ℝ) * D
  refine ⟨U^2+1, by positivity, ?_⟩
  intro r hr hrN i a ha
  have hu (σ : SpinConfiguration 2) : |array r i a σ| ≤ U := by
    simp only [array, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ ∈ box r, D := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (ha x)).trans (h i _)
      _ ≤ U := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (Finset.card_le_card (Cut.box_subset hrN))) h₀
  have hs := Displacement.Report.estimate (3*r) hu
  have hi := ((array_local hr i a).wall (by positivity)).int_pow (3*r) 2
  have hh := integral_mono hi (integrable_const (U^2)) (fun σ =>
    pow_le_pow_left₀ (abs_nonneg _) (hs σ) 2)
  rw [integral_const, probReal_univ, one_smul] at hh
  exact hh.trans ((le_add_of_nonneg_right zero_le_one).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast hr))))

theorem SquareAt.mono {V V' : ℝ} (h : SquareAt V r) (hv : V ≤ V') : SquareAt V' r :=
  fun i a ha => (h i a ha).trans (mul_le_mul_of_nonneg_right hv (sq_nonneg _))

theorem scales {b M r : ℕ} (hb : 2 ≤ b) (hm : 64 ≤ M) (hr : M*b ≤ r) :
    let s := r/M
    b ≤ s ∧ M*s ≤ r ∧ 3*s ≤ r ∧ s < r ∧ (r:ℝ) ≤ (2*(M:ℝ))*s := by
  intro s
  have hp : 0 < M := by omega
  have hs : b ≤ s := (Nat.le_div_iff_mul_le hp).mpr ((Nat.mul_comm _ _).le.trans hr)
  have hu : M*s ≤ r := Nat.mul_div_le _ _
  have hv : 64*s ≤ r := (Nat.mul_le_mul_right s hm).trans hu
  refine ⟨hs, hu, by omega, by omega, ?_⟩
  have hg : r < M*(s+1) := Nat.lt_mul_div_succ _ hp
  have hf := Nat.mul_le_mul_left M (by omega : s+1 ≤ 2*s)
  have hz : r ≤ 2*M*s := hg.le.trans (hf.trans_eq (by ring))
  exact_mod_cast hz

theorem bounded_square (ht : Current.BoundedTwist) (hp : BoundedPrediction) :
    ∃ V : ℝ, 0 < V ∧ ∀ r : ℕ, 0 < r → SquareAt V r := by
  obtain ⟨b,hb,L,hL,hF⟩ := first_at ht hp
  obtain ⟨n,C,A,hc⟩ := costs ht
  obtain ⟨U,hU,hu⟩ := remote_of_twist ht
  let δ := 1 / (4*256*4000000*U)
  have hδ : 0 < δ := by unfold δ; positivity
  have hsmall : 2*256*4000000*U*δ ≤ 1/2 := le_of_eq (by unfold δ; field_simp; ring)
  obtain ⟨M,hM,hm⟩ := hu δ hδ
  let q := 2*(M:ℝ)
  have hq : 0 < q := by unfold q; positivity
  let D := L*q/δ
  have hD : 0 < D := by unfold D; positivity
  have hd : L*q ≤ D*δ := le_of_eq (div_mul_cancel₀ _ hδ.ne').symm
  obtain ⟨T,hT,hinit⟩ := initial (M * max b n)
  let V := max T (2 * (D^2 + cost C L q))
  have hV : 0 < V := hT.trans_le (le_max_left _ _)
  have hv : D^2 + cost C L q ≤ V / 2 := by
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact le_max_right _ _
  refine ⟨V,hV,?_⟩
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    rcases le_total r (M * max b n) with h | h
    · exact (hinit _ hr h).mono (le_max_left _ _)
    obtain ⟨hs,hh,hu,hl,hq⟩ := scales (le_trans hb (le_max_left _ _)) hM h
    exact upgrade hc hm hU hV hL hδ hD hsmall hd hv (ih _ hl (by omega))
      (hF _ (by omega)) (hF _ (by omega)) (by omega) (by omega) hh hu hq


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Construction Construction.Displacement Construction.Displacement.Posterior
open Construction.Displacement.Report (wall)
open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation renaming shift → push

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {R r s n : ℕ} {A B C : ℝ}
  {i : Fin 3} {a : Site → ℝ} {x y : Site} {X Y H : Observable}


open Construction.WallGate

theorem wall_square (hν : IsFreeBoundaryState betaChi ν) (hC : 0 < C) (hr : 0 < r)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hs : DependsOn X (cubeWall r : Set Site)) :
    (∫ σ, X σ ^ 2 ∂ν.toMeasure) ≤ C * normMoment r 2 X := by
  have hw := wall_bound hν hC hr hc (x := fun _ : Fin 1 => 0)
    (fun _ _ h => (h (Subsingleton.elim _ _)).elim)
  have ht := hw (fun _ => X*X) (fun _ => hX.mul hX)
    (fun _ _ _ h => congrArg₂ (· * ·) (hs h) (hs h))
  have he (σ : SpinConfiguration 2) :
      QFTInfra.Lattice.MaximalCorrelation.translate 0 σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simpa only [boxWord, Fin.prod_univ_one, Pi.mul_apply, he, pow_one, ← sq, abs_pow, sq_abs,
    normMoment] using ht

theorem volume_square (hC : 0 < C) (hr : 0 < r) (hs : r ≤ s)
    (hc : Cost betaChi (box (4*r)) (box r) (cubeWall (4*r)) C)
    (hX : IsBoundedObservable X) (hd : DependsOn X (cubeWall r : Set Site)) :
    (∫ σ, X σ ^ 2 ∂(freeCube s).toMeasure) ≤ C * normMoment r 2 X := by
  have hu := (hd.mono (Finset.coe_subset.mpr Finset.sdiff_subset))
  have ht := cube_comparison hc hC hr hs (hX.mul hX)
    (fun _ _ h => congrArg₂ (· * ·) (hu h) (hu h))
  simpa only [Pi.mul_apply, ← sq, abs_pow, sq_abs, normMoment] using ht

theorem J_square {V : ℝ} (hv : SquareAt V (2*r)) (hr : 0 < r) (i : Fin 3) :
    normMoment (6*r) 2 (wall (6*r) (J r i)) ≤ 144*V := by
  have hp : 0 < (r:ℝ) := by exact_mod_cast hr
  rw [J_array hr, wall_coeff, normMoment_smul, abs_of_nonneg (by positivity : 0 ≤ 6/(r:ℝ)),
    show 6*r = 3*(2*r) by omega]
  refine (mul_le_mul_of_nonneg_left (hv i _ (scaled_le hr i))
    (sq_nonneg (6/(r:ℝ)))).trans_eq ?_
  push_cast
  field_simp
  ring

theorem BoundedPrediction.both (h : BoundedPrediction) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Both ν := by
  obtain ⟨C,hC,hc⟩ := cost_inner ht
  obtain ⟨V,hV,hv⟩ := bounded_square ht h
  refine ⟨C*(144*V), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with r hr i
  have hx : IsBoundedObservable (J r i) := .of_continuous (J_continuous _ _)
  have hs := (J_dependsOn r i).mono (Finset.coe_subset.mpr
    (Cut.box_subset (by omega : 2*r ≤ 6*r)))
  have hl := wall_dependsOn (by positivity) hx.1 hs
  have hy := hx.gibbsAverage (box (6*r-1))
  have hcost := hc (6*r) (by omega)
  have hh := mul_le_mul_of_nonneg_left (J_square (hv _ (by positivity)) hr i) hC.le
  exact ⟨(wall_square hν hC (by positivity) hcost hy hl).trans hh,
    fun k hk => (volume_square hC (by positivity) hk hcost hy hl).trans hh⟩

theorem BoundedMirror.both (h : BoundedMirror ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Both ν :=
  (h.predictions hν ht).both hν ht

theorem BoundedMirror.clipped (h : BoundedMirror ν) (hν : IsFreeBoundaryState betaChi ν)
    (ht : Current.BoundedTwist) : Clipped ν :=
  (h.both hν ht).truncate hν ht


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
