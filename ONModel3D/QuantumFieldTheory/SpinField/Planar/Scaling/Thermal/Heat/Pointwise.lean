module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Physical

/-! Both one-sided bounds for an actual unnormalized external
dipole, with the magnetic two-point expectation kept on the right.
Only a single joint thermal insertion kernel is used. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Reheat (profile)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {u : ℕ → ℕ}
    {t Δ e a b M ε : ℝ} {P Q : FieldLaw 2} {h : HeatedLimit ν S p (Unit.T ν) t u Q P}
    {E : SingleBond}

theorem pointwise (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (ha : 0 < a) (hb : 0 < b) (hw : Sections E a b M)
    (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ d z, separated a b s d z →
      |pair E d z| ≤ profile P (Critical.Interaction.radius (d.1-d.2)) * (C * s ^ (-3+ε)) := by
  obtain ⟨C,hC,hb'⟩ := (he.charts hg hb hw).point hf hν hS hp hT hr hd ht hz hg hε
  refine ⟨C,hC,?_⟩
  filter_upwards [hb',eventually_gt_atTop 0] with s hs hs' d z hsep
  have hmem : z ∈ Sensor.off d := hsep.off hs' ha (Metric.mem_closedBall_self (by simp))
  let x : Sensor.Observation h := ⟨d,z,hsep.1,hmem,he.sensor hsep.1⟩
  have hpos := hg.positive _ (radius_pos (sub_ne_zero.mpr hsep.1))
  rw [he.recover hg hsep.1 hmem, abs_mul,abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_left (hs x hsep) hpos.le

/-- In the normalized observation all estimates concern the same
positive inverse temperature, for every sufficiently large radius.
The constant for the integrated estimate works at every radius. -/
theorem budget (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) (ha : 0 < a) (hb : 0 < b) (hw : Sections E a b M)
    (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ d z, separated a b s d z →
      let U := profile P (Critical.Interaction.radius (d.1-d.2))
      Integrable (pair E d) ∧ (∫ x, pair E d x) / U ≤ C ∧
        0 ≤ pair E d z / U ∧ pair E d z / U ≤ C * s ^ (-3+ε) := by
  obtain ⟨A,hA,hI⟩ := he.total hf hν hS hp hT hr hd ht hz hg
  obtain ⟨B,_,hJ⟩ := he.pointwise hf hν hS hp hT hr hd ht hz hg ha hb hw hε
  refine ⟨max A B,hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hJ,eventually_gt_atTop 0] with s hs hs' d z hd'
  have hpos := hg.positive _ (radius_pos (sub_ne_zero.mpr hd'.1))
  have hmem : z ∈ Sensor.off d := hd'.off hs' ha (Metric.mem_closedBall_self (by simp))
  obtain ⟨hi,hi'⟩ := hI d hd'.1
  have hn : 0 ≤ pair E d z := by
    refine he.nonneg hT ht.le (Sign.neutral 1) (y := ![d.1,d.2]) (v := z)
      (pair_injective hd'.1) ?_ (w := 0) le_rfl
    intro i
    fin_cases i
    · exact hmem.1
    · exact hmem.2
  exact ⟨hi,((div_le_iff₀' hpos).mpr hi').trans (le_max_left _ _),div_nonneg hn hpos.le,
    ((div_le_iff₀' hpos).mpr ((le_abs_self _).trans (hs d z hd'))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- Construct the dipole hypotheses for the mass contradiction.
The local tests can be chosen independently at every fixed arity
and every positive loss, before sending the outer radius to infinity. -/
theorem tests (he : Insertion h E) (hf : Consistent ν S p Q)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hT : Tendsto (Unit.T ν) atTop atTop)
    (hr : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e) (ht : 0 < t)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) t) atTop (𝓝 0))
    (hg : Relative (profile P)) {κ : ℝ}
    (hw : ∀ i : ℕ, ∀ δ > (0:ℝ), ∃ (j : ℕ) (a b M α D K : ℝ),
      0 < b ∧ Sections E a b M ∧ 0 < α ∧ 1 ≤ K ∧
      ∀ᶠ s : ℝ in atTop, ∃ (X : Type) (q v : X → ℝ) (ready : X → Prop),
        localClass P κ i s ⊆ Set.range v ∧ Cluster q v ready s α D K (s ^ (-(11:ℝ))) ∧
        ∀ z, ready z → ∃ x ∈ family h a b s, ∃ w ∈ localClass P κ j s, ∃ L,
          Nonempty (Trial ((x.data hf hν hS hp hT hr hd ht hz).marking hν hS hp hT ht hg)
            s (s ^ (min δ 1)) w L) ∧
          Nonempty (Contraction (v z) L (s ^ (min δ 1)) (s ^ (-(11:ℝ))))) :
    DipoleTests h hν hS hp hT ht hg κ := by
  intro i δ hδ
  obtain ⟨j,a',b',M',α,D,K,hb,hs,hα,hK,hw⟩ := hw i δ hδ
  have hy := (he.charts hg hb hs).localWindow hf hν hS hp hT hr hd ht hz
  refine ⟨j,_,M'+2,α,D,K,hy,hα,hK,?_⟩
  filter_upwards [hw] with s hs'
  obtain ⟨X,q,v,ready,hv,hq,hr'⟩ := hs'
  refine ⟨X,q,v,ready,hv,hq,fun z hz' => ?_⟩
  obtain ⟨x,hx,hw'⟩ := hr' z hz'
  exact ⟨_,⟨x,hx,rfl⟩,hw'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Insertion
