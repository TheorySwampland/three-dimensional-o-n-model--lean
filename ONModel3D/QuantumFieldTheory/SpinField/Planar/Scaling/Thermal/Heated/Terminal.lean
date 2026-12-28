module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Contraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Expansion
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Witness

/-! From the raw short-distance estimates and the radial derivative
test to actual dipole trials. The strict exponents need not be equal.
All the radii and arity cutoffs in the induction are chosen on the
one fixed heated realization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal

open Critical Heat Filter NonGaussian Set
open Reheat (profile)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {t : ℝ} {u : ℕ → ℕ}
    {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond} {Δ e κ η : ℝ}
    {he : Insertion h E} {hf : Consistent ν S p Q}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hb : Bond.Recovers ν hS p} {hd : Bond.Detected Q Δ e} {ht : 0 < t}
    {hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0)}
    {hg : Reheat.Strict (profile P) η}

theorem Tests.separated (hw : Tests he hf hν hS hp hb hd ht hz hg.relative κ)
    (hΔ : 0 < Δ) (hκ : 0 ≤ κ) (hex : Heated.Expansion P Δ) :
    SeparatedTrials he hf hν hS hp hb hd ht hz hg.relative κ := by
  have hT := hb.tendsto_T hν hp
  obtain ⟨C,hC,hc⟩ := Origin.pairCost hν hS hp h hT ht.le hd hΔ.le hz
  intro N δ hδ
  have hδ' := lt_min hδ zero_lt_one
  obtain ⟨j,b,hb',htest⟩ := hw N δ hδ
  let v := min b 1 / 2
  have hv : 0 < v := half_pos (lt_min hb' zero_lt_one)
  obtain ⟨m,K,hK,hst⟩ := regular hex hg.relative hΔ.le N hv
  have hpay := payment hν hS hp h hT ht.le hz hg N C K Δ hδ'
  obtain ⟨a,⟨ha,ha'⟩,hh⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (lt_min hb' (by norm_num : (0:ℝ) < 1/2)))).and hpay).exists
  obtain ⟨hab,ha₂⟩ := lt_min_iff.mp ha'
  refine ⟨j+1,a,ha,?_⟩
  filter_upwards [eventually_gt_atTop 1,htest,hst,hh,interval hb' m,
    (tendsto_rpow_atTop hδ').eventually_ge_atTop 2] with s hs htrial hreg hcost hi h₂ hs' x hx hsep
  have hpos := zero_lt_one.trans hs
  by_cases hn : x.n = 0
  · obtain ⟨y⟩ := Arrangement.nonempty hs.le (show 1 ≤ j+1 by omega)
    refine ⟨0,by rw [norm_zero]; positivity,y.response P κ,⟨y,rfl⟩,0,
      ⟨emptyTrial _ _ _ (zero_le_two.trans h₂)⟩,?_⟩
    rw [vacuum hν hS hp h hT ht.le hz hg.relative hs' x hn κ]
    exact ⟨emptyContraction h₂ (by positivity)⟩
  have hsep' : Apart x.x s b := fun j k hjk =>
    (Real.rpow_le_rpow_of_exponent_le hs.le (neg_le_neg hab.le)).trans (hsep j k hjk)
  obtain ⟨i,z,hz',w,hw',L,M,hu,hder⟩ := htrial hs' x (Nat.pos_of_ne_zero hn) hx hsep'
  have hN := (Nat.pos_of_ne_zero hn).trans_le x.size
  have hres := hreg x hx i _ hsep (cutoff (b := b) hs.le hN ha₂.le)
  have hD : s ^ (-a) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr ha.le)⟩
  have hr : s ^ (-v) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity,Real.rpow_le_one_of_one_le_of_nonpos hs.le (neg_nonpos.mpr hv.le)⟩
  exact ⟨z,hz',w,localClass_mono hs.le (Nat.le_succ _) P κ hw',L,hu,
    contraction hf hν hS hp hb hd h ht hC.le hc hΔ hκ hz hg.relative hs' hD hsep
      ((hx i).trans (by linarith)) hr hK (zero_le_two.trans h₂) (hcost x hx hsep)
      hres hi hder⟩

theorem Tests.dipoles (hw : Tests he hf hν hS hp hb hd ht hz hg.relative κ)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (hκ : Δ ≤ κ) (hex : Heated.Expansion P Δ)
    (hc : ∀ N : ℕ, ∃ M, Insertion.Sections E (margin N) (N+1) M) :
    DipoleTests h hν hS hp (hb.tendsto_T hν hp) ht hg.relative κ :=
  transfer he hf hν hS hp hb hd ht hz hg.relative (hΔ.le.trans hκ) hκ hc
    (hex.short hg.relative hΔ.le hΔ' (hΔ.le.trans hκ))
    (hw.separated (hg := hg) hΔ (hΔ.le.trans hκ) hex)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal
