module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Silent.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Slope.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Averaged readings along a sequence of cells, divided by a diverging
size which bounds all their norms in free boxes. The sensors at the same
cells converge to a stationary model. The conditional expectations given
all letters then have a silent limit in the model. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Critical (RealTest)
open Filter Finset
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Outer)
open LocalTest (regular)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {b : ℕ}

/-- Sensors of cells of growing width near a stationary model, and one
size D for all norms of the centred readings. -/
structure Sequence (ν : ProbabilityMeasure Ω) (v : Model Q Δ b A) (κ δ : ℝ) (M : ℕ → ℝ) (l : Ultrafilter ℕ)
    (L : ℕ → ℕ) (D : ℕ → ℝ) (p : ℕ → Letters A) (P : ∀ i, Sensor A 0 (L i)) : Prop where
  reported : ∀ i, Reported ν (p i) (P i) κ δ
  homogeneous : ∀ i, Homogeneous (p i)
  words : Words l p v.q
  turned : ∀ i (g : Group3) σ j a,
    ((P i).read (turn g σ) (site g.1 j)).mass (v.U.letter g a) = ((P i).read σ j).mass a
  scale : Tendsto L l atTop
  size : Tendsto D l atTop
  bounded : ∀ k, ∀ᶠ i in (l : Filter ℕ), height ν k (L i) ≤ M k*D i

/-- The reading divided by the size. -/
@[expose] def unitary (ν : ProbabilityMeasure Ω) (m : ℕ) (d : ℝ) (σ : Ω) : ℝ := d⁻¹*centred ν m σ

theorem supported_unitary (ν : ProbabilityMeasure Ω) (m : ℕ) (d : ℝ) :
    Supported (5*(2*m+1)) (unitary ν m d) := (supported_centred ν m).mul _

theorem power_prior {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) : ∃ C : ℝ, 0 < C ∧
    ∀ m k : ℕ, 0 < k → (∫ σ, |centred ν m σ|^k ∂ν.toMeasure) ≤ C*height ν k m^k := by
  obtain ⟨C,hC,h⟩ := prior_moment hν
  refine ⟨C,hC,fun m k hk => ?_⟩
  rw [height_power ν hk]
  have h₁ := h m k (∫ τ, reading m τ ∂ν.toMeasure) hk
  have h₂ : cellLaw m = (volumeLaw betaChi (box (128*(2*m+1))) 0 (Stress.Fixed.exterior 0)).toMeasure := by
    rw [cellLaw,Stress.Fixed.Construction.freeCube,show 4*(32*(2*m+1)) = 128*(2*m+1) by ring]
  rw [h₂]
  exact h₁

omit [Nonempty A] in
theorem gradient_smul {p : Letters A} (hp : ∀ S x, 0 < entries p S x) (hh : Homogeneous p) {V : Hilbert p}
    {a a' D D' : ℝ} (c : ℝ) (ha : 0 < a) (ha' : 0 < a') (hV : Decays p 2 a D (canon hp V))
    (hW : Decays p 2 a' D' (canon hp (c•V))) (i : Site) :
    Carrier.gradient hh (canon hp (c•V)) i = c • Carrier.gradient hh (canon hp V) i := by
  refine (canon_gradient hp (c•V) hh ha' le_rfl hW i).unique ?_
  refine ((canon_gradient hp V hh ha le_rfl hV i).const_smul c).congr_fun fun u => ?_
  rw [map_smul,map_smul]

/-- The constants depend on the state, the floor κ and the bounds M only. -/
theorem sequence_budget {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∀ M : ℕ → ℝ, ∃ (N d E : ℕ → ℝ), (∀ k, 1 ≤ N k) ∧ (∀ k, 0 < k → 0 < d k ∧ 0 < E k) ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {Q : FieldLaw 2} {Δ : ℝ} {b : ℕ} {v : Model Q Δ b A} {κ δ : ℝ} {l : Ultrafilter ℕ} {L : ℕ → ℕ}
      {D : ℕ → ℝ} {p : ℕ → Letters A} {P : ∀ i, Sensor A 0 (L i)} (h : Sequence ν v κ δ M l L D p P),
      δ ≤ δ₀ → ∀ k, 0 < k →
        (∀ᶠ i in (l : Filter ℕ), (∫ σ, |unitary ν (L i) (D i) σ|^k ∂ν.toMeasure) ≤ N k) ∧
        ∀ᶠ i in (l : Filter ℕ), Decays (p i) (2*k) (d k) (E k) (canon (h.reported i).entries_pos
          ((h.reported i).vector fun _ => unitary ν (L i) (D i))) := by
  obtain ⟨δ₀,hδ₀,him⟩ := image_budget hν
  obtain ⟨C,hC,hprior⟩ := power_prior hν
  choose d' hd' him using him
  refine ⟨δ₀,hδ₀,fun M => ?_⟩
  let N (k : ℕ) := max 1 (C*|M k|^k)
  have hN (k : ℕ) : 1 ≤ N k := le_max_left _ _
  choose E' hE' him using fun k hk => him k hk 5 (N (4*k)) (hN _)
  refine ⟨N,fun k => if h : 0 < k then d' k h else 1,fun k => if h : 0 < k then E' k h else 1,hN,
    fun k hk => by simp only [dite_eq_left hk]; exact ⟨hd' k hk,hE' k hk⟩,?_⟩
  intro A _ _ _ _ Q Δ b v κ δ l L D p P h hδ
  have hmom (k : ℕ) (hk : 0 < k) : ∀ᶠ i in (l : Filter ℕ),
      (∫ σ, |unitary ν (L i) (D i) σ|^k ∂ν.toMeasure) ≤ N k := by
    filter_upwards [h.bounded k,h.size.eventually_gt_atTop 0] with i hi hd
    have h₁ : (∫ σ, |unitary ν (L i) (D i) σ|^k ∂ν.toMeasure) =
        ((D i)^k)⁻¹*∫ σ, |centred ν (L i) σ|^k ∂ν.toMeasure := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun σ => ?_)
      change |(D i)⁻¹*centred ν (L i) σ|^k = _
      rw [abs_mul,mul_pow,abs_of_pos (inv_pos.mpr hd),inv_pow]
    rw [h₁]
    refine le_trans ?_ (le_max_right _ _)
    rw [inv_mul_le_iff₀ (by positivity)]
    refine (hprior _ k hk).trans ?_
    have h₂ : height ν k (L i) ≤ |M k| * D i :=
      hi.trans (mul_le_mul_of_nonneg_right (le_abs_self _) hd.le)
    have h₃ := pow_le_pow_left₀ (show 0 ≤ height ν k (L i) from lpNorm_nonneg) h₂ k
    rw [mul_pow] at h₃
    exact (mul_le_mul_of_nonneg_left h₃ hC.le).trans_eq (by ring)
  intro k hk
  refine ⟨hmom k hk,?_⟩
  simp only [dite_eq_left hk]
  filter_upwards [hmom (4*k) (by omega)] with i hi
  exact him k hk (h.reported i) hδ (supported_unitary ν (L i) (D i)) hi

/-- The conditional expectations have a limit which no low energy sees. -/
theorem sequence_limit {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily}
    {q : RealTest} (hS : IsRawField S) (hq : q ≠ 0) :
    ∃ δ₁ > (0:ℝ), ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {Q : FieldLaw 2} {Δ : ℝ} {b : ℕ} (_ : Q ∈ clusterLaws ν S q) {v : Model Q Δ b A} (_ : Outer v)
      {κ δ : ℝ} {M : ℕ → ℝ} {l : Ultrafilter ℕ} {L : ℕ → ℕ}
      {D : ℕ → ℝ} {p : ℕ → Letters A} {P : ∀ i, Sensor A 0 (L i)} (h : Sequence ν v κ δ M l L D p P),
      δ ≤ δ₁ → ∀ {d E : ℕ → ℝ}, (∀ k, 0 < k → 0 < d k ∧ 0 < E k) →
      (∀ k, 0 < k → ∀ᶠ i in (l : Filter ℕ), Decays (p i) (2*k) (d k) (E k) (canon (h.reported i).entries_pos
        ((h.reported i).vector fun _ => unitary ν (L i) (D i)))) →
      ∃ x : regular v.fixed, Follows l p v.q (fun i => (h.reported i).vector fun _ => unitary ν (L i) (D i)) x.val ∧
        Decays v.q 2 (d 1) (E 1) (canon (model_positive v) x.val) ∧ Silent v x ∧
        HasSum (Letter.Packet.Field.Plane.pair v x x) 0 := by
  obtain ⟨δ₁,hδ₁,hslope⟩ := slope_bound hν
  obtain ⟨δ₂,hδ₂,him⟩ := image_budget hν
  obtain ⟨a,ha,him⟩ := him 1 one_pos
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,?_⟩
  intro A _ _ _ _ Q Δ b hQ v he κ δ M l L D p P h hδ d E hd hf
  let hp (i : ℕ) := (h.reported i).entries_pos
  let V (i : ℕ) := (h.reported i).vector fun _ => unitary ν (L i) (D i)
  have h1 := hd 1 one_pos
  obtain ⟨W,hW⟩ := exists_follows (V := V) hp (model_positive v) h.words (k := 1) le_rfl h1.1 (hf 1 one_pos)
  have hdec (k : ℕ) (hk : 0 < k) : Decays v.q (2*k) (d k) (E k) (canon (model_positive v) W) :=
    canon_limit hp (model_positive v) h.words hW (by omega) (hf k hk)
  let x : regular v.fixed := ⟨W,regular_budget v (d := d) (D := E) fun k hk => ⟨(hd k hk).1,hdec k hk⟩⟩
  have hκ := (h.reported 0).positive
  obtain ⟨C,hC,hs⟩ := hslope κ hκ (h.reported 0).one
  have hz : Tendsto (fun i => ‖Carrier.gradient (h.homogeneous i) (canon (hp i) (V i)) 0‖) l (𝓝 0) := by
    have hl := (tendsto_inv_atTop_zero.comp h.size).mul_const C
    rw [zero_mul] at hl
    refine squeeze_zero' (.of_forall fun i => norm_nonneg _) ?_ hl
    filter_upwards [hf 1 one_pos,h.size.eventually_gt_atTop 0,h.scale.eventually_ge_atTop 1] with i hi hD hL
    have hR := h.reported i
    have hc : Local 0 fun _ : Site → A => centred ν (L i) :=
      local_spins (supported_centred ν (L i)).measurable (supported_centred ν (L i)).bounded.choose_spec
    have hV : V i = (D i)⁻¹ • hR.vector fun _ => centred ν (L i) := hR.vector_mul hc _
    obtain ⟨B,_,hB'⟩ := him 5 (max 1 (∫ σ, |centred ν (L i) σ|^4 ∂ν.toMeasure)) (le_max_left _ _)
    have hB : Decays (p i) 2 a B (canon (hp i) (hR.vector fun _ => centred ν (L i))) :=
      hB' hR (hδ.trans (min_le_right _ _)) (supported_centred ν (L i)) (le_max_right _ _)
    have hi' : Decays (p i) 2 (d 1) (E 1) (canon (hp i) ((D i)⁻¹ • hR.vector fun _ => centred ν (L i))) := by
      rw [← hV]
      exact hi
    rw [hV,gradient_smul (hp i) (h.homogeneous i) _ ha h1.1 hB hi',norm_smul,
      Real.norm_of_nonneg (inv_pos.mpr hD).le]
    exact mul_le_mul_of_nonneg_left (hs hR (hδ.trans (min_le_left _ _)) hL (h.homogeneous i)) (inv_pos.mpr hD).le
  have hg := gradient_limit hp (model_positive v) hκ (fun i => reported_lower (h.reported i)) h.homogeneous
    v.homogeneous h.words hW h1.1 h1.2 (hf 1 one_pos) hz
  have hg' := model_gradient v (x := x) h1.1 (hdec 1 one_pos) hg
  have hsym : x ∈ v.U.Sym v.fixed := by
    refine follows_symmetric v h.words hW (fun g => .of_forall fun i n y => ?_) (.of_forall fun i => ?_)
    · have h₁ := word_turn hν (h.reported i) (supported_unitary ν (L i) (D i)) g (φ := v.U.letter g)
        (h.turned i g) (fun σ => by rw [unitary,unitary,centred_turn]) n y
      refine Eq.trans (congrArg (fun z => ⟪(Hilbert.tests (p i)).word (box n) z,V i⟫) (funext fun j => ?_)) h₁
      refine congrArg (v.U.letter g).symm (congrArg y (Subtype.ext ?_))
      change v.U.site g j.val = site g.1 j.val
      rw [v.sites]
    · rw [word_mean (h.reported i) (supported_unitary ν (L i) (D i))]
      have hi := supported_integrable (supported_reading (L i)) ν.toMeasure
      have h₁ : (∫ σ, centred ν (L i) σ ∂ν.toMeasure) = 0 := by
        refine (integral_sub hi (integrable_const _)).trans ?_
        rw [integral_const,probReal_univ,one_smul,sub_self]
      exact (integral_const_mul _ _).trans (by rw [h₁,mul_zero])
  have hsil := silent_of_gradient hν hS hq hQ he hsym hg'
  exact ⟨x,hW,hdec 1 one_pos,hsil,silent_sum hν hS hq hQ he hsil hg'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
