module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Range
import Mathlib.Tactic.Linarith

/-! Arbitrary local readings have vectors in the physical vacuum space.
If the distance of these vectors to the magnetic range decays with a
power of the mirror distance, then so does the hidden part of every
mirror on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (Realization Sides face face_le space recordSpace)
open Recovery.Plane.Embedding (j j_realize lattice realVector)
open Recovery.Strong.Mesh (field)
open Equator.Rigid (axialUnit axialUnit_limit normalizedLaw Growth)
open Eliminate (sampleMesh vanishing radius_limit)
open Eliminate.Origin.Outside (turn turn_preserving)
open Letter.Packet.Field.Radial (System)
open UniqueCFT.Entropy.Kosaki (complexVector)
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane (family toWhole embed embed_toWhole nested_le)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : Spacing} {Δ K q D : ℝ}

/-- On one physical realization of each sequence, every vector which
represents the reflected readings is close to a magnetic vector. The
realization may depend on the readings and on the mirrors. -/
def NearAlong (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (K q D : ℝ) (r : ℕ → ℕ) : Prop :=
  Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∀ (X : ∀ i, Eliminate.Wall.Test (r i)) (M : ℝ), 0 < M →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
    ∀ (h : ℕ → ℕ) (u : ℝ), K < u → Tendsto (fun i => (h i : ℝ) / r i) atTop (𝓝 u) →
    ∀ (ha : Vanishing (sampleMesh R ∘ r))
      (hl : Tendsto (fun i => law ν S (axialUnit hν) (sampleMesh R (r i))) atTop
        (𝓝 (normalizedLaw Q)))
      (hn : (normalizedLaw Q).toMeasure ≠ Measure.dirac (0 : Field 2)),
    ∃ (ρ : Measure Recovery.Block.Coupling.Space) (_ : IsProbabilityMeasure ρ)
      (π : ℕ → Recovery.Block.Coupling.Space → Ω) (G : Recovery.Block.Coupling.Space → Field 2)
      (c : Realization ρ ν.toMeasure (normalizedLaw Q) π G
        (fun i => field S (axialUnit hν) (sampleMesh R (r i))))
      (U : Ultrafilter ℕ) (W : Ultrafilter (ℕ × ℕ)) (t : ℕ → ℝ)
      (hu : (U : Filter ℕ) ≤ atTop) (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
      (ht : Tendsto t atTop atTop)
      (he : ∀ n, (sampleMesh R (r n)).val = (Real.exp (t n))⁻¹),
      ∀ (v : Ultra.sections (family ν)) (y : Plane.Hilbert hν (nested_le U hW) (ht.mono_left hu)),
        toWhole hν hW (ht.mono_left hu) y = Ultra.vector U v →
        (∀ᶠ i in atTop, ⇑(v.val i).val =ᵐ[ν.toMeasure] fun σ =>
          (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) | face] σ : ℂ)) →
        ∃ x : space (normalizedLaw Q),
          ‖y - j c hν hS ha hl hn hu (nested_le U hW) ht he x‖ ≤ D*M*(K/u)^q

def Near (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (K q D : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, NearAlong hν hS p Q R K q D r

/-- It suffices to control positive strictly increasing radii.
The concluding comparison only asks for a frequent estimate. -/
theorem Near.hidden_of_strict {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    (h : ∀ r : ℕ → ℕ, StrictMono r → (∀ i, 0 < r i) →
      NearAlong hν hS p Q R (2/R.val) q D r)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (s : System Q Δ) (hR : R.val < 1/4096) : Hidden hν S p Q R (2/R.val) q (D+1) := by
  intro r₀ hr₀ hl₀ X₀ M hM hx₀ k₀ u hu hk₀
  obtain ⟨l,hl',hr'⟩ := strictMono_subseq_of_tendsto_atTop hr₀
  let f := fun i : ℕ => l (i+1)
  have hf : Tendsto f atTop atTop := hl'.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  let r := r₀ ∘ f
  let X : ∀ i, Eliminate.Wall.Test (r i) := fun i => X₀ (f i)
  let k := k₀ ∘ f
  have hrs : StrictMono r := hr'.comp (strictMono_id.add_const 1)
  have hrp : ∀ i, 0 < r i := fun i => (Nat.zero_le _).trans_lt (hr' (Nat.succ_pos i))
  have hr : Tendsto r atTop atTop := hrs.tendsto_atTop
  have hl : Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) :=
    hl₀.comp hf
  have hk : Tendsto (fun i => (k i : ℝ) / r i) atTop (𝓝 u) := hk₀.comp hf
  have hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M := hf.eventually hx₀
  let a := sampleMesh R ∘ r
  have ha : Vanishing a := (vanishing R).comp hr
  have hR₀ : 0 < R.val := R.property
  have hlarge : 4096 < u := lt_trans ((lt_div_iff₀ hR₀).mpr (by linarith only [hR])) hu
  have hu₀ : 0 < u := lt_trans (by norm_num) hlarge
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ha hl (hg.unit hν hS hp hQ)).1
  have hn := (Letter.Packet.Field.Plane.source s hν hS hp hQ).2
  obtain ⟨ρ,hρ,π,G,c,U,W,t,hU,hW,ht,he,hnear⟩ :=
    h r hrs hrp hr hl X M hM hx k u hu hk ha hv hn
  have hfar : ∀ᶠ i in atTop, 64 * r i + 1 < k i := by
    filter_upwards [hr.eventually_gt_atTop 0,hk.eventually (eventually_ge_nhds hlarge)]
      with i hi he
    rw [le_div_iff₀ (Nat.cast_pos.mpr hi)] at he
    have : 4096*r i ≤ k i := by exact_mod_cast he
    omega
  obtain ⟨v,F,B,hB,hF⟩ := Eliminate.Origin.Face.sequence hν hr hfar X hM.le hx
  have har : Tendsto (fun i => Real.exp (-(t i)) * (r i : ℝ)) atTop (𝓝 R.val) := by
    have h₁ := (radius_limit R).comp hr
    refine h₁.congr fun i => ?_
    change (sampleMesh R (r i)).val * (r i : ℝ) = _
    rw [he,Real.exp_neg]
  obtain ⟨y,hy⟩ := Eliminate.Origin.Outside.prepare hν hW hU (ht.mono_left hU) hr hR₀ har
    hlarge hk v F hB (hF.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.1,hi.2.2.2.2.2⟩)
  obtain ⟨x,hx'⟩ := hnear v y hy (hF.mono fun _ hi => hi.2.2.2.2.1)
  have hj : toWhole hν hW (ht.mono_left hU)
      (j c hν hS ha hv hn hU (nested_le U hW) ht he x) = Ultra.vector U (lattice c x) := by
    apply (embed hν (nested_le U hW)).injective
    rw [embed_toWhole,j_realize]
    rfl
  let θ := M*(2/R.val/u)^q
  have hθ : 0 < θ := mul_pos hM (Real.rpow_pos_of_pos (div_pos (div_pos two_pos hR₀) hu₀) q)
  have hd : ‖Ultra.vector U v - Ultra.vector U (lattice c x)‖ ≤ D*θ := by
    rw [← hy,← hj,← map_sub,LinearIsometry.norm_map]
    exact hx'.trans_eq (mul_assoc _ _ _)
  have hreal : ∀ᶠ i in U, ∃ f : Lp ℝ 2 ν.toMeasure, (v.val i).val = complexVector f := by
    filter_upwards [hF.filter_mono hU] with i hi
    have hm : MemLp ((X i).val ∘ reindex (turn (k i))) 2 ν.toMeasure := by
      obtain ⟨C,hC⟩ := (X i).property.1.2
      exact (MemLp.of_bound (X i).property.1.1.aestronglyMeasurable C
        (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ))).comp_measurePreserving
          (turn_preserving hν (k i))
    have hm' := hm.condExp (m := face) one_le_two
    exact ⟨hm'.toLp _,Lp.ext (hi.2.2.2.2.1.trans ((Complex.ofRealCLM.coeFn_compLp' _).trans
      (hm'.coeFn_toLp.fun_comp Complex.ofRealCLM)).symm)⟩
  obtain ⟨b,hb,hb'⟩ := Range.real_part c hν hS ha hv hn hU hreal x
  obtain ⟨Y,w,hY,hw,hw'⟩ := Range.approximate c hν hS ha hv hn hU b hb (half_pos hθ)
  have hdist : ‖Ultra.vector U v - Ultra.vector U w‖ < (D+1)*θ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _
      (Ultra.vector U (lattice c (realVector b hb))) _).trans_lt ?_
    rw [norm_sub_rev (Ultra.vector U (lattice c (realVector b hb)))]
    linarith only [hb'.trans hd,hw',hθ]
  refine ⟨_,_,Y,.forward,hY,
    hf.frequently ((Eventually.frequently ?_ : ∃ᶠ i in (U : Filter ℕ), _).filter_mono hU)⟩
  rw [← map_sub] at hdist
  filter_upwards [hF.filter_mono hU,(Ultra.norm_vector U (v-w)).eventually_lt_const hdist]
    with i hi hlt
  have h₁ : Integrable ((X i).val ∘ reindex (turn (k i))) ν.toMeasure :=
    (turn_preserving hν (k i)).integrable_comp_of_integrable ((X i).property.1.integrable ν)
  have h₂ : MemLp (Y ∘ field S (axialUnit hν) (a i)) 2 ν.toMeasure :=
    hY.memLp_comp ν.toMeasure (c.measurable i)
  have h₃ : MemLp ((X i).val ∘ reindex (turn (k i)) - Y ∘ field S (axialUnit hν) (a i)) 2
      ν.toMeasure := by
    obtain ⟨C,hC⟩ := (X i).property.1.2
    exact ((MemLp.of_bound (X i).property.1.1.aestronglyMeasurable C
      (.of_forall fun σ => (Real.norm_eq_abs _).trans_le (hC σ))).comp_measurePreserving
        (turn_preserving hν (k i))).sub h₂
  refine (Face.norm_real (v := v.val i - w.val i)
    (h₃.condExp (m := face) one_le_two) ?_).symm.trans_le (hlt.le.trans_eq (mul_assoc _ _ _).symm)
  refine (Lp.coeFn_sub _ _).trans ?_
  filter_upwards [hi.2.2.2.2.1,hw i,condExp_sub h₁ (h₂.integrable one_le_two) face]
    with σ hσ hσ' he'
  rw [Pi.sub_apply,hσ,hσ',he',Pi.sub_apply,Complex.ofReal_sub]
  rfl

theorem Near.hidden {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    (h : Near hν hS p Q R (2/R.val) q D) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (s : System Q Δ) (hR : R.val < 1/4096) : Hidden hν S p Q R (2/R.val) q (D+1) :=
  Near.hidden_of_strict (fun r _ _ => h r) hp hQ s hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
