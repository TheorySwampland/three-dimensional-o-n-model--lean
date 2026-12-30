module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Power
public import UniqueCFT.Conformal.Spectrum.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A vector with a Lipschitz heat orbit at zero belongs to the
domain of the real-time generator. Positivity of the heat semigroup
makes the smoothed energies Cauchy in norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Clock

open Filter Set UniqueCFT.Diamond.Domain
open Rigid.Special.Axis.Dilation
open scoped Topology InnerProductSpace Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : OneParameterUnitaryGroup H} {A : TubeAxis H} (h : Continues A U)
    {s t C : ℝ} {x : H}

theorem bounded (hx : x ∈ U.generatorDomain)
    (hb : ∀ s ∈ Ioc (0:ℝ) 1, ‖h.heat.T s x - x‖ ≤ C * s) :
    ‖energy U x‖ ≤ C := by
  have hd := (h.heat.derivative x hx 0 self_mem_Ici).Ioi_of_Ici
  rw [h.heat.zero,hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi] at hd
  suffices ‖-energy U x‖ ≤ C by rwa [norm_neg] at this
  refine le_of_tendsto hd.norm ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [slope_def_module,sub_zero,h.heat.zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.1),
    inv_mul_le_iff₀ hs.1,mul_comm]
  exact hb s hs

theorem shifted_energy (hx : x ∈ U.generatorDomain) (ht : 0 ≤ t) :
    energy U (h.heat.T t x) = h.heat.T t (energy U x) := by
  have hd := ((A.act (vertical t)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_energy U hx)
  change HasDerivAt (fun s => h.heat.T t (U.U s x))
    (A.act (vertical t) (Complex.I • energy U x)) 0 at hd
  simp only [h.heat.commute t ht,map_smul] at hd
  exact (energy_derivative_eq U hd).2

theorem smoothed (hs : 0 < s)
    (hb : ∀ t ∈ Ioc (0:ℝ) 1, ‖h.heat.T t x - x‖ ≤ C * t) :
    ‖energy U (h.heat.T s x)‖ ≤ C := by
  refine bounded h (h.mem hs x) fun t ht => ?_
  rw [← h.heat.add _ _ ht.1.le hs.le,add_comm,h.heat.add _ _ hs.le ht.1.le,← map_sub]
  exact (h.heat.contract _ hs.le _).trans (hb _ ht)

theorem distance (hs : 0 < s) (hst : s ≤ t) (x : H) :
    dist (energy U (h.heat.T s x)) (energy U (h.heat.T t x)) ^ 2 ≤
      ‖energy U (h.heat.T s x)‖^2 - ‖energy U (h.heat.T t x)‖^2 := by
  let a := (t-s)/2
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hst) zero_le_two
  have he : t = a + (a+s) := by unfold a; ring
  let y := energy U (h.heat.T s x)
  have hm (t : ℝ) (ht : 0 < t) : h.heat.T t x ∈ U.generatorDomain := h.mem ht x
  have hy : energy U (h.heat.T t x) = h.heat.T a (h.heat.T a y) := by
    rw [he,h.heat.add _ _ ha (add_nonneg ha hs.le),shifted_energy h (hm _ (add_pos_of_nonneg_of_pos ha hs)) ha,
      h.heat.add _ _ ha hs.le,shifted_energy h (hm _ hs) ha]
  rw [hy,dist_eq_norm,norm_sub_sq (𝕜 := ℂ)]
  have hi : ⟪y,h.heat.T a (h.heat.T a y)⟫_ℂ = ⟪h.heat.T a y,h.heat.T a y⟫_ℂ :=
    h.symmetric ha _ _
  rw [hi,inner_self_eq_norm_sq]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (h.heat.contract a ha (h.heat.T a y)) 2]

theorem domain (hb : ∀ s ∈ Ioc (0:ℝ) 1, ‖h.heat.T s x - x‖ ≤ C * s) :
    x ∈ U.generatorDomain := by
  let F (s : ℝ) := energy U (h.heat.T s x)
  let M := (fun s => ‖F s‖^2) '' Ioi 0
  have hm : M.Nonempty := ⟨_,1,zero_lt_one,rfl⟩
  have hb' : BddAbove M := by
    refine ⟨C^2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact pow_le_pow_left₀ (norm_nonneg _) (smoothed h ht hb) 2
  have hh : Cauchy (map F (𝓝[>] 0)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance,fun ε hε => ?_⟩
    obtain ⟨_,⟨a,ha,rfl⟩,hk⟩ := exists_lt_of_lt_csSup hm (sub_lt_self _ (sq_pos_of_pos hε))
    have hd {s t : ℝ} (hs : s ∈ Ioc 0 a) (ht : t ∈ Ioc 0 a) (hst : s ≤ t) :
        dist (F s) (F t) < ε := by
      have hu : ‖F s‖^2 ≤ sSup M := le_csSup hb' ⟨s,hs.1,rfl⟩
      have hi : dist (F s) (F t)^2 ≤ ‖F s‖^2 - ‖F t‖^2 := distance h hs.1 hst x
      have hj : dist (F t) (F a)^2 ≤ ‖F t‖^2 - ‖F a‖^2 := distance h ht.1 ht.2 x
      have hp : dist (F s) (F t)^2 < ε^2 := by linarith only [hu,hi,hj,hk,sq_nonneg (dist (F t) (F a))]
      nlinarith only [hp,hε]
    refine ⟨F '' Ioc 0 a,mem_map.mpr (mem_of_superset (Ioc_mem_nhdsGT ha)
      (subset_preimage_image _ _)),?_⟩
    rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
    rcases le_total s t with he | he
    · exact hd hs ht he
    rw [dist_comm]
    exact hd ht hs he
  obtain ⟨y,hy⟩ := cauchy_iff_exists_le_nhds.mp hh
  refine (UniqueCFT.GNS.Spectrum.closed_energy U ?_ (h.heat_tendsto x) (y := y) hy).1
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.mem ht x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.MirrorCap.Clock
