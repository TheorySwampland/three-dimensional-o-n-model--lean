module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Family.Bound

/-! A scalar shell integral can be estimated from pointwise
mixed limits. One sample suffices after adjusting its signed
coefficient within the total variation bound. This does not
require uniformity of the lattice approximation over the shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Source (density)
open Wall (vacuum)
open scoped Topology

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ}
  {V : ℝ → κ → ι → Wall.Observable} {d C L s : ℝ}
open Radial (generator jet)
variable {p : ℝ → κ → ι → Site} {A : ι → Observable}
  {F : ℝ → ℝ} {k n : ℕ} {y M R : ℝ}

/-- A limit with a prescribed number of stress insertions. Each
point of the integration domain may use its own lattice cutoff. -/
def Element (l : Filter ι) (m : Filter κ) (N : ι → ℕ)
    (V : ℝ → κ → ι → Wall.Observable) (p : ℝ → κ → ι → Site)
    (A : ι → Observable) (s d M y : ℝ) (k : ℕ) (r : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∃ᶠ z in m.curry l,
    ∃ w : Word k ⌊s * N z.2⌋₊ (A z.2) (s ^ d • ⇑(V (s * y) z.1 z.2)),
      w.Shell M (p (s * y) z.1 z.2) (steps (s * y) (N z.2)) ∧ |r - w.value| < δ

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {g W : Ω → ℝ} {r δ : ℝ}

private theorem point {P : Ω → Prop} (hm : 0 < M) (hδ : 0 < δ)
    (hr : δ ≤ |r|) (hg : Integrable g μ) (hu : (∫ x, |g x| ∂μ) ≤ M)
    (he : r = ∫ x, g x * W x ∂μ) (hp : ∀ᵐ x ∂μ, P x) :
    ∃ x, P x ∧ ∃ b : ℝ, |b| ≤ M ∧ |r - b * W x| ≤ δ / 2 := by
  let t := |r| - δ/2
  have ht : 0 < t := by unfold t; linarith
  have hh : ∃ x, P x ∧ t / M < |W x| := by
    by_contra! h
    have h₀ : |r| ≤ (∫ x, |g x| ∂μ) * (t/M) := by
      rw [he,← Real.norm_eq_abs,← integral_mul_const]
      refine norm_integral_le_of_norm_le (hg.abs.mul_const _) ?_
      filter_upwards [hp] with x hx
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_left (h x hx) (abs_nonneg _)
    have h₁ := h₀.trans ((mul_le_mul_of_nonneg_right hu (div_pos ht hm).le).trans_eq
      (mul_div_cancel₀ _ hm.ne'))
    unfold t at h₁
    linarith only [h₁,hδ]
  obtain ⟨x,hx,hv⟩ := hh
  have hw := (div_pos ht hm).trans hv
  have hr' := hδ.trans_le hr
  let u := t / |r| * r
  have hu' : |u| = t := by
    rw [show u = t / |r| * r from rfl,abs_mul,abs_of_pos (div_pos ht hr'),div_mul_cancel₀ _ hr'.ne']
  refine ⟨x,hx,u / W x,?_,?_⟩
  · rw [abs_div,hu',div_le_iff₀ hw]
    exact ((div_lt_iff₀' hm).mp hv).le
  · have he' : r - u = δ / 2 / |r| * r := by
      unfold u t
      field_simp
      ring
    rw [div_mul_cancel₀ _ (abs_pos.mp hw),he',abs_mul,
      abs_of_pos (div_pos (half_pos hδ) hr'),div_mul_cancel₀ _ hr'.ne']

theorem insertion_of_integral [l.NeBot] [m.NeBot] (hm : 0 < M)
    (hg : Integrable g μ) (hu : (∫ x, |g x| ∂μ) ≤ M)
    (he : (-1) ^ k * jet d (scaled s d F) k y = ∫ x, g x * W x ∂μ)
    (hw : ∀ᵐ x ∂μ, Element l m N V p A s d M y k (W x)) :
    Insertion l m N V p A F s d M y k := by
  intro δ hδ
  by_cases hr : |(-1) ^ k * jet d (scaled s d F) k y| < δ
  · refine (frequently_curry_iff _).mpr (Eventually.frequently (.of_forall fun _ =>
      Eventually.frequently (.of_forall fun _ => ?_)))
    exact ⟨0,Fin.elim0,Fin.elim0,by simpa using hm.le,fun i => Fin.elim0 i,by simpa using hr⟩
  obtain ⟨x,hx,b,hb,hb'⟩ := point hm hδ (le_of_not_gt hr) hg hu he hw
  refine (hx (δ / 2 / M) (by positivity)).mono ?_
  rintro z ⟨w,hw',he'⟩
  refine ⟨1,fun _ => b,fun _ => w,by simpa using hb,fun _ => hw',?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul]
  refine (abs_sub_le _ (b * W x) _).trans_lt ?_
  rw [← mul_sub,abs_mul]
  have hu' := (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left he' hm)
  rw [mul_div_cancel₀ _ hm.ne'] at hu'
  exact (add_lt_add_of_le_of_lt hb' hu').trans_eq (add_halves _)

end


open Critical Critical.Interaction QFTInfra.Foundation
open Stress (Tensor)
open Stress.Fixed.Construction (meshSite)
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Shell.Visitor (Schedule physical)
open Stress.Fixed.Gap.Visitor (unitShell compact_unitShell)
open Stress.Fixed.Gap.Infinity (Priced gain remote_reduced scheduled_estimate)
open Stress.Fixed.Gap.Compact (productControl)
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open StatisticalMechanics.PhaseDiagram

/-- The spectator is an arbitrary bounded lattice reading with a
price at a single fixed physical radius. It can include the entire
inner cluster. On the outer shell only the scheduled stress is used. -/
def Outer (H : ℝ → ℝ) : Prop :=
  ∃ (n : ℕ → ℕ) (X : ℕ → Observable) (z : Spacing → Spacing)
    (Δ B : ℝ) (r : ℕ → ℕ+) (C E : ℝ) (A : Point 2 → Tensor) (K : ℝ → Point 2 → ℝ),
    Tendsto n atTop atTop ∧ Priced n X ∧ Schedule Δ B z (mesh ∘ n) r C ∧ 0 < E ∧
    (∀ u ∈ unitShell, (A u).IsSymm ∧ ∀ i j, |A u i j| ≤ E) ∧
    ∀ᶠ L in atTop, H L = L ^ 4 * (∫ u in unitShell, K L u) ∧
      ∀ u ∈ unitShell, ∀ δ > (0 : ℝ), ∃ᶠ j in atTop,
        |K L u - Stress.Fixed.Gap.pairing (XY.freeState betaChi) (X j)
          (QFTInfra.LatticeMaximalCorrelation.shift (meshSite (n j - 1) (L • u))
            (physical Δ B z (mesh (n j)) (r j) (A u)))| < δ

theorem Outer.vanish {H : ℝ → ℝ} (h : Outer H) (ht : Current.BoundedTwist) :
    Tendsto H atTop (𝓝 0) := by
  obtain ⟨n,X,z,Δ,B,r,C,E,A,K,hn,hp,hs,hE,hA,hK⟩ := h
  obtain ⟨q,D,k,hq,hD,hk,hg⟩ := gain free_at_chi ht
  obtain ⟨V,hV,hc⟩ := productControl free_at_chi ht
  obtain ⟨U,_,hv⟩ := remote_reduced hc hV hn hq hD hk hg hp
  have hX : ∀ᶠ j in atTop, IsBoundedObservable (X j) := by
    obtain ⟨_,_,_,_,hu⟩ := hp
    exact hu.mono fun _ h => h.1
  let M := V^2 * U * E * (2*C) * (64:ℝ)^q * (64:ℝ)^(3:ℝ)
  have hf := (tendsto_rpow_neg_atTop (sub_pos.mpr hq)).const_mul (M * volume.real unitShell)
  rw [mul_zero] at hf
  have hg' : Tendsto (fun L : ℝ => L/64) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  apply squeeze_zero_norm' _ hf
  filter_upwards [eventually_gt_atTop (0:ℝ),hK,hg'.eventually hv] with L hL hL' hR
  have hb (u : Point 2) (hu : u ∈ unitShell) :
      ‖K L u‖ ≤ M * L ^ (-q) * L ^ (-(3:ℝ)) := by
    rw [Real.norm_eq_abs]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hd := scheduled_estimate free_at_chi hn hs hc hR hX hL hu
      (hA u hu).1 hE (hA u hu).2
    obtain ⟨j,hj,hj'⟩ := ((hL'.2 u hu δ hδ).and_eventually hd).exists
    have he := (abs_sub_abs_le_abs_sub _ _).trans hj.le
    refine (sub_le_iff_le_add'.mp he).trans (add_le_add ?_ le_rfl)
    refine hj'.trans_eq ?_
    unfold M
    rw [Real.div_rpow hL.le (by norm_num : (0:ℝ) ≤ 64),
      Real.div_rpow hL.le (by norm_num : (0:ℝ) ≤ 64),
      Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 64)]
    simp only [div_inv_eq_mul]
    ring
  rw [hL'.1,norm_mul,Real.norm_eq_abs,abs_of_pos (pow_pos hL _)]
  have hh := norm_setIntegral_le_of_norm_le_const (f := K L)
    (μ := volume) compact_unitShell.measure_lt_top hb
  refine (mul_le_mul_of_nonneg_left hh (pow_pos hL 4).le).trans_eq ?_
  rw [show -(q-1) = 4 + -q + -(3:ℝ) by ring, Real.rpow_add hL,Real.rpow_add hL,
    Real.rpow_ofNat]
  ring

/-- One Ward balance at each successive shell. The test at the
origin remains fixed. No derivative of that test occurs. -/
def Balance (F : ℝ → ℝ) (K : ℕ → ℝ → ℝ) (d R : ℝ) (n : ℕ) : Prop :=
  (∀ y : ℝ, R < y → K 0 y = F y) ∧
    ∀ k : ℕ, k ≤ n → ∀ y : ℝ, R < y → ∃ H : ℝ → ℝ, Outer H ∧
      ∀ᶠ L in atTop, H L - K (k+1) y = generator d (K k) y

theorem Balance.iterate {K : ℕ → ℝ → ℝ} (h : Balance F K d R n)
    (ht : Current.BoundedTwist) (hk : k ≤ n+1) (hy : R < y) :
    (-1 : ℝ) ^ k * jet d F k y = K k y := by
  induction k generalizing y with
  | zero => simpa only [pow_zero,one_mul,jet] using (h.1 y hy).symm
  | succ k ih =>
    obtain ⟨H,hh,he⟩ := h.2 k (by omega) y hy
    have hv := (hh.vanish ht).sub_const (K (k+1) y)
    rw [zero_sub] at hv
    have hu : generator d (K k) y = -K (k+1) y :=
      tendsto_nhds_unique tendsto_const_nhds (hv.congr' he)
    have hl : K k =ᶠ[𝓝 y] fun t => (-1 : ℝ) ^ k * jet d F k t :=
      (eventually_gt_nhds hy).mono fun t h' => (ih (by omega) h').symm
    rw [generator,hl.deriv_eq,deriv_const_mul_field,(ih (by omega) hy).symm] at hu
    rw [jet,generator,pow_succ,← neg_eq_iff_eq_neg.mpr hu]
    ring

theorem Balance.insertion [l.NeBot] [m.NeBot] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g W : Ω → ℝ} {K : ℕ → ℝ → ℝ} (h : Balance (scaled s d F) K d R n)
    (ht : Current.BoundedTwist) (hk : k ≤ n+1) (hy : R < y)
    (hm : 0 < M) (hg : Integrable g μ) (hu : (∫ x, |g x| ∂μ) ≤ M)
    (he : K k y = ∫ x, g x * W x ∂μ)
    (hw : ∀ᵐ x ∂μ, Element l m N V p A s d M y k (W x)) :
    Insertion l m N V p A F s d M y k :=
  insertion_of_integral hm hg hu ((h.iterate ht hk hy).trans he) hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior
end
