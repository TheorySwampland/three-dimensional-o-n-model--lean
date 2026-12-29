module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.L2
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Triangle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Transfer of prices to larger walls. The reflected norms of the cluster
law control the prices on all fine lattices, with an arbitrary power
of the ratio of the two walls on the initial price. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Metric
open Stress.Fixed (Observable IsBoundedObservable prediction prediction_nonneg)
open Stress.Fixed.Shell (mirror mirror_sq mirror_nonneg)
open Equator.Rigid (axialUnit normalizedKernel)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

namespace Table

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {ρ M R r A b : ℝ} {T : Table}

/-- Restrict to a subsequence. -/
def Mesh.sub (m : Mesh ν F p Q R) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Mesh ν F p Q R where
  spacing := m.spacing ∘ k
  radius := m.radius ∘ k
  site := m.site ∘ k
  vanishing := m.vanishing.comp hk
  law := m.law.comp hk
  scale := m.scale.comp hk
  tracks x hx := (m.tracks x hx).comp hk

theorem below {s : ℝ} (hs : r < s) : ∀ x ∈ ball (0 : Point 2) r, x 2 < s := fun x hx =>
  ((le_abs_self _).trans ((norm_le_pi_norm x 2).trans (mem_ball_zero_iff.mp hx).le)).trans_lt hs

theorem apart_below {s : ℝ} (hs : r < s) :
    Disjoint (ball (0 : Point 2) r) (turn s '' ball 0 r) := by
  refine Set.disjoint_left.mpr fun x hx ⟨y,hy,he⟩ => ?_
  have h₁ := below hs x hx
  have h₂ := below hs y hy
  rw [← he,turn_height] at h₁
  linarith only [h₁,h₂]

/-- Reflected norms on the lattice converge while the plane moves. -/
theorem Mesh.mirror_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hT : T ∈ Clean (ball 0 r)) (m : Mesh ν F p Q R) {h : ℕ → ℕ} {s : ℝ}
    (hs : r < s) (hh : Tendsto (fun i => (m.spacing i).val * (h i : ℝ)) atTop (𝓝 s)) :
    Tendsto (fun i => mirror ν (m.read hν T i) (h i)) atTop
      (𝓝 (Real.sqrt (value (normalizedKernel Q) (T * reflect s T)))) := by
  have hk : Tendsto (fun i => (m.spacing i).val * ((2 * (h i : ℤ) : ℤ) : ℝ)) atTop (𝓝 (2*s)) :=
    (hh.const_mul 2).congr fun i => by push_cast; ring
  exact (pair_limit hν hS hp m.vanishing m.law hT hT (apart_below hs)
    (fun x _ => m.tracks x (Set.mem_univ x)) (fun x _ => m.tracks x (Set.mem_univ x)) hk).sqrt

/-- A power bound for the reflected norms of the cluster law holds on
all fine lattices, up to a small error, simultaneously for all planes. -/
theorem Mesh.mirror_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField F) (hp : p ≠ 0)
    (hT : T ∈ Clean (ball 0 r)) (hr : 0 < r) (m : Mesh ν F p Q R)
    (hA : ∀ s ∈ Set.Icc (2*r) R,
      s^b * Real.sqrt (value (normalizedKernel Q) (T * reflect s T)) ≤ A)
    {k : ℕ → ℕ} (hk : Tendsto (fun i => (m.spacing i).val * (k i : ℝ)) atTop (𝓝 r))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ h : ℕ, 2 * k i ≤ h → h ≤ m.radius i →
      ((m.spacing i).val * h)^b * mirror ν (m.read hν T i) h ≤ A + ε := by
  by_contra hn
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  push Not at hbad
  choose h h₁ h₂ h₃ using hbad
  have hφ' := hφ.tendsto_atTop
  let u (i : ℕ) : ℝ := (m.spacing (φ i)).val * h i
  have hlow : ∀ i, 2 * ((m.spacing (φ i)).val * (k (φ i) : ℝ)) ≤ u i := fun i => by
    have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).mpr (h₁ i))
      (m.spacing (φ i)).property.le
    rw [Nat.cast_mul,Nat.cast_ofNat] at this
    exact (le_of_eq (by ring)).trans this
  have hhigh : ∀ i, u i ≤ (m.spacing (φ i)).val * (m.radius (φ i) : ℝ) := fun i =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h₂ i)) (m.spacing (φ i)).property.le
  have hbd : ∀ᶠ i in atTop, u i ∈ Set.Icc 0 (R+1) := by
    filter_upwards [(m.scale.comp hφ').eventually_lt_const (lt_add_one R)] with i hi
    exact ⟨mul_nonneg (m.spacing (φ i)).property.le (Nat.cast_nonneg _),(hhigh i).trans hi.le⟩
  obtain ⟨s,_,ψ,hψ,hs⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R+1)).tendsto_subseq' hbd.frequently
  have hψ' := hψ.tendsto_atTop
  have hc := hφ'.comp hψ'
  have hsr : 2*r ≤ s := le_of_tendsto_of_tendsto' ((hk.comp hc).const_mul 2) hs fun i => hlow (ψ i)
  have hsR : s ≤ R := le_of_tendsto_of_tendsto' hs (m.scale.comp hc) fun i => hhigh (ψ i)
  have hpos : 0 < s := (mul_pos two_pos hr).trans_le hsr
  have hm := (m.sub hc).mirror_limit hν hS hp hT (h := h ∘ ψ)
    ((lt_mul_of_one_lt_left hr one_lt_two).trans_le hsr) hs
  have ht := (hs.rpow_const (p := b) (Or.inl hpos.ne')).mul hm
  have hle := ge_of_tendsto' ht fun i => (h₃ (ψ i)).le
  linarith only [hle,hA s ⟨hsr,hsR⟩,hε]

/-- The price at a large wall is controlled by the price at a small wall
with an arbitrary power of the ratio, and by the reflected norms. -/
theorem transfer (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → ∀ {T : Table} {r R M A : ℝ}, 0 < r → 2*r < R → 0 ≤ A →
      T ∈ Clean (ball 0 r) → Priced hν F p Q T r M →
      (∀ s ∈ Set.Icc (2*r) R,
        s^b * Real.sqrt (value (normalizedKernel Q) (T * reflect s T)) ≤ A) →
      Priced hν F p Q T R (C * (r^b * M + A) / R^b) := by
  have ht := Current.bounded_twist
  obtain ⟨C,hC,hc⟩ := (Stress.Fixed.Shell.detects hν ht).transfersL2 hν
    (Stress.Fixed.Construction.predictionComparison ht) hb
  refine ⟨C,hC,?_⟩
  intro F p Q hS hp hQ T r R M A hr hR hA hT h hmir m ε hε
  have hR' : 0 < R := (mul_pos two_pos hr).trans hR
  have hM := h.nonneg hQ hr.le
  let m' := m.shift 0 r hr.le
  have hread (i) : m'.read hν T i = m.read hν T i := by
    refine congrArg (fun π => sample _ π T) (funext fun y => ?_)
    change m.site i (y+0) - Collision.cell (m.spacing i) 0 = m.site i y
    have hz : Collision.cell (m.spacing i) 0 = 0 := by
      funext j
      simp [Collision.cell]
    rw [add_zero,hz,sub_zero]
  have hRb : 0 < R^b := Real.rpow_pos_of_pos hR' _
  have hlim (δ : ℝ) : Tendsto (fun i => C * (((m.spacing i).val * (m'.radius i : ℝ))^b * (M+δ) +
      (A+δ)) / ((m.spacing i).val * (m.radius i : ℝ))^b) atTop
        (𝓝 (C * (r^b*(M+δ) + (A+δ)) / R^b)) :=
    ((((m'.scale.rpow_const (Or.inl hr.ne')).mul_const _).add_const _).const_mul C).div
      (m.scale.rpow_const (Or.inl hR'.ne')) hRb.ne'
  have hcont : Tendsto (fun δ : ℝ => C * (r^b*(M+δ) + (A+δ)) / R^b) (𝓝[>] 0)
      (𝓝 (C * (r^b*M + A) / R^b)) := by
    have hd : Continuous fun δ : ℝ => C * (r^b*(M+δ) + (A+δ)) / R^b := by fun_prop
    have := (hd.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    simpa only [add_zero] using this
  obtain ⟨δ,hδ,hδ'⟩ := ((hcont.eventually_lt_const (lt_add_of_pos_right _ hε)).and
    self_mem_nhdsWithin).exists
  have hrad : Tendsto m'.radius atTop atTop := by
    have hz : Tendsto (fun i => ((m.spacing i).val)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨m.vanishing,.of_forall fun i => (m.spacing i).property⟩)
    have := Tendsto.pos_mul_atTop hr m'.scale hz
    refine tendsto_natCast_atTop_iff.mp (this.congr fun i => ?_)
    change (m.spacing i).val * _ * _ = _
    rw [mul_right_comm,mul_inv_cancel₀ (m.spacing i).property.ne',one_mul]
  filter_upwards [hrad.eventually hc,h m' δ hδ',m'.inside (hν := hν) hT,m.positive hR',
    m.mirror_bound hν hS hp hT hr hmir m'.scale hδ',(hlim δ).eventually_lt_const hδ,
    (m'.scale.const_mul 2).eventually_lt m.scale hR] with i hi hprice hin hpos hmir hfin hfit
  have ha := (m.spacing i).property
  rw [hread] at hprice hin
  have hx : IsBoundedObservable (m.read hν T i) := sample_bounded _ _ T
  have hx' : MemLp (m.read hν T i) 2 ν.toMeasure := by
    obtain ⟨B,hB⟩ := hx.2
    exact .of_bound hx.1.aestronglyMeasurable B (.of_forall hB)
  have hfit' : 2 * m'.radius i ≤ m.radius i := by
    have h₁ : (m.spacing i).val * (2 * (m'.radius i : ℝ)) < (m.spacing i).val * m.radius i :=
      lt_of_eq_of_lt (by change _ = 2 * ((m.spacing i).val * _); ring) hfit
    exact_mod_cast ((mul_lt_mul_iff_right₀ ha).mp h₁).le
  have hab : 0 < (m.spacing i).val^b := Real.rpow_pos_of_pos ha _
  have hL := hi (m.radius i) hfit' _ hx.1 hx' hin ((A+δ) / (m.spacing i).val^b)
    (div_nonneg (add_nonneg hA (Set.mem_Ioi.mp hδ').le) hab.le) fun h h₁ h₂ => by
      rw [le_div_iff₀ hab,mul_right_comm,← Real.mul_rpow (Nat.cast_nonneg _) ha.le,
        mul_comm (h:ℝ)]
      exact hmir h h₁ h₂
  have hLp : 0 < ((m.spacing i).val * (m.radius i : ℝ))^b :=
    Real.rpow_pos_of_pos (mul_pos ha (Nat.cast_pos.mpr hpos)) _
  refine le_trans ?_ hfin.le
  rw [le_div_iff₀ hLp,Real.mul_rpow ha.le (Nat.cast_nonneg _),
    Real.mul_rpow ha.le (Nat.cast_nonneg _)]
  calc
    _ = (m.spacing i).val^b * ((m.radius i : ℝ)^b * prediction (m.read hν T i) (m.radius i)) := by ring
    _ ≤ (m.spacing i).val^b * (C * ((m'.radius i : ℝ)^b *
        prediction (m.read hν T i) (m'.radius i) + (A+δ) / (m.spacing i).val^b)) :=
      mul_le_mul_of_nonneg_left hL hab.le
    _ = C * ((m.spacing i).val^b * (m'.radius i : ℝ)^b *
        prediction (m.read hν T i) (m'.radius i) + (A+δ)) := by field_simp
    _ ≤ _ := by gcongr

end Table

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Mobius
end
