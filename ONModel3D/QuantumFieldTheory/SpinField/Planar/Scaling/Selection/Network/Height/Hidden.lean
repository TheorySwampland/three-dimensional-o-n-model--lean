module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Returns
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Relay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Face
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Lattice

/-! Two statements on arbitrary local readings give the common magnetic
state of all outer templates and one mirror. The first is the signed
estimate at an intermediate wall. The second says that the part of the
reflected vector off the magnetic range decays with a given power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height

open Critical NonGaussian MeasureTheory Filter Stress.Fixed StatisticalMechanics
open Stiffness.Markov (reindex)
open Recovery.Plane (Sides face exists_realization)
open Recovery.Strong.Mesh (field)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Equator.Rigid (axialUnit axialUnit_limit normalizedLaw Growth)
open Eliminate (low step sampleMesh vanishing radius_limit)
open Eliminate.Origin (Middle)
open Eliminate.Origin.Outside (turn)
open Letter.Packet.Field.Radial (System interior inward)
open Letter.Packet.Field.Plane (remote)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Window (readings outer outside synth dual_apply)
open ContinuousLinearMap (adjoint)
open scoped Topology RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {R : Spacing} {Δ K C D q : ℝ}

/-- One bounded magnetic cylinder, on either side of the turned plane,
carries the reflected vector up to the power q of the distance. The
cylinder may depend on the sequence of readings and of mirrors. -/
def Hidden (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (K q D : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∀ (X : ∀ i, Eliminate.Wall.Test (r i)) (M : ℝ), 0 < M →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M) →
    ∀ (h : ℕ → ℕ) (u : ℝ), K < u → Tendsto (fun i => (h i : ℝ) / r i) atTop (𝓝 u) →
    ∃ (V V' : Set (QFTInfra.Foundation.Point 2)) (Y : Field 2 → ℝ), Sides V V' ∧ Cylinder V Y ∧
      ∃ᶠ i in atTop, Eliminate.Origin.Cube.l2 ν.toMeasure
        (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) -
          Y ∘ field S (axialUnit hν) (sampleMesh R (r i)) | face]) ≤ D*M*(K/u)^q

private theorem extract {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {f : ℕ → E} {x : E} {m : ℕ → ℝ} {A : ℝ} {U : Ultrafilter ℕ}
    (hU : (U : Filter ℕ) ≤ atTop) (hf : Tendsto f (U : Filter ℕ) (𝓝 x))
    (hm : ∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ), m i ≤ A + ε) :
    ∃ l : ℕ → ℕ, Tendsto l atTop atTop ∧ Tendsto (f ∘ l) atTop (𝓝 x) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, m (l i) ≤ A + ε := by
  let g (i : ℕ) := max 0 (m i - A)
  have hg : Tendsto g (U : Filter ℕ) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun t ht => .of_forall fun i => ht.trans_le (le_max_left _ _),
      fun ε hε => ?_⟩
    filter_upwards [hm (ε/2) (half_pos hε)] with i hi
    exact max_lt_iff.mpr ⟨hε,by linarith only [hi,hε]⟩
  obtain ⟨l,hl,hs⟩ := ((hf.prodMk_nhds hg).mapClusterPt.mono hU).tendsto_subseq
  refine ⟨l,hl.tendsto_atTop,hs.fst_nhds,fun ε hε => ?_⟩
  have he : Tendsto (g ∘ l) atTop (𝓝 0) := hs.snd_nhds
  filter_upwards [he.eventually_lt_const hε] with i hi
  linarith only [(le_max_right 0 (m (l i) - A)).trans_lt hi]

theorem relay (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (s : System Q Δ)
    (hR : R.val < 1/4096) (hC : 0 ≤ C) (hm : Middle ν S p Q R C)
    (hh : Hidden hν S p Q R (2/R.val) q D) {κ : Type} [Fintype κ]
    [FiniteDimensional ℝ (low Q Δ q)] (e : OrthonormalBasis κ ℝ (low Q Δ q))
    (Y : κ → readings (remote 0 unit)) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q)) :
    Relay ν e r (fun n i => outside hS (axialUnit hν) (sampleMesh R (r n)) (Y i))
      (adjoint (synth e (outer s ∘ Y))) (2/R.val) C D := by
  intro k hk X M hM hx h u hu hh'
  let r' := r ∘ k
  let a := sampleMesh R ∘ r'
  have hr' : Tendsto r' atTop atTop := hr.comp hk
  have ha : Vanishing a := (vanishing R).comp hr'
  have hl' : Tendsto (fun i => law ν S (probeUnit ν S p) (a i)) atTop (𝓝 Q) := hl.comp hk
  have har : Tendsto (fun i => (a i).val * (r' i : ℝ)) atTop (𝓝 R.val) := (radius_limit R).comp hr'
  have hR₀ : 0 < R.val := R.property
  have hlarge : 4096 < u := lt_trans ((lt_div_iff₀ hR₀).mpr (by linarith only [hR])) hu
  have hdel : 2 < R.val*u := by rw [mul_comm]; exact (div_lt_iff₀ hR₀).mp hu
  obtain ⟨V,V',Z,hs,hZ,hf⟩ := hh r' hr' hl' X M hM hx h u hu hh'
  let A := {i | Eliminate.Origin.Cube.l2 ν.toMeasure
    (ν.toMeasure[(X i).val ∘ reindex (turn (h i)) -
      Z ∘ field S (axialUnit hν) (a i) | face]) ≤ D*M*(2/R.val/u)^q}
  have : NeBot (atTop ⊓ 𝓟 A) := frequently_mem_iff_neBot.mp hf
  let U := Ultrafilter.of (atTop ⊓ 𝓟 A)
  have hU₀ : (U : Filter ℕ) ≤ atTop ⊓ 𝓟 A := Ultrafilter.of_le _
  have hU : (U : Filter ℕ) ≤ atTop := hU₀.trans inf_le_left
  have hA : ∀ᶠ i in (U : Filter ℕ), i ∈ A := (hU₀.trans inf_le_right) (mem_principal_self A)
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hv := (axialUnit_limit hν hS hp ha hl' (hg.unit hν hS hp hQ)).1
  have hn := (Letter.Packet.Field.Plane.source s hν hS hp hQ).2
  obtain ⟨ρ,hρ,π,G,c⟩ := exists_realization (ν := ν) hS hv
  obtain ⟨N,d,hd,hd',han,hsig⟩ := hm r' hr' hl'
  have hN : ∀ᶠ i in atTop, r' i < N i := by
    filter_upwards [har.eventually_lt han hd] with i hi
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a i).property).mp hi)
  obtain ⟨P,hB,hP⟩ := (hsig X M hM.le hx).present hν (mul_nonneg hC hM.le) hN hS ha hv hn
    s (hR₀.trans hd) hd' han c hU
  have hc : Tendsto (fun i => (a i).val * (h i : ℝ)) atTop (𝓝 (R.val*u)) := by
    refine (har.mul hh').congr' ?_
    filter_upwards [hr'.eventually_gt_atTop 0] with i hi
    change (a i).val * (r' i : ℝ) * ((h i : ℝ) / (r' i : ℝ)) = _
    rw [mul_assoc,mul_div_cancel₀ _ (Nat.cast_pos.mpr hi).ne']
  have hfar : ∀ᶠ i in atTop, 64 * r' i + 1 < h i := by
    filter_upwards [hr'.eventually_gt_atTop 0,hh'.eventually (eventually_ge_nhds hlarge)]
      with i hi he
    rw [le_div_iff₀ (Nat.cast_pos.mpr hi)] at he
    have : 4096*r' i ≤ h i := by exact_mod_cast he
    omega
  have hNh : ∀ᶠ i in atTop, N i < h i := by
    filter_upwards [han.eventually_lt hc (by linarith only [hd',hdel])] with i hi
    exact Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ (a i).property).mp hi)
  let L : Spacing := ⟨R.val*u/2,div_pos (zero_lt_two.trans hdel) zero_lt_two⟩
  have hstep : L.val⁻¹ = 2/R.val/u := by
    change (R.val*u/2)⁻¹ = 2/R.val/u
    rw [inv_div,div_mul_eq_div_div]
  obtain ⟨v,_,_,_,hv'⟩ := Eliminate.Origin.Face.sequence hν hr' hfar X hM.le hx
  have hmir := Face.mirror (R := L) c hν hS ha hv hn hU s hc
    (by change 1 ≤ R.val*u/2; linarith only [hdel])
    (by change R.val*u/2 < R.val*u; linarith only [hdel]) hNh
    (fun i => (X i).property.1) hP
    (hv'.mono fun _ hi => ⟨hi.2.2.2.1,hi.2.2.2.2.1⟩) hs hZ hA
  rw [hstep] at hmir
  let w := inward s 0 unit P
  have hrow : Tendsto (fun i => Eliminate.Wall.row e ν (r' i)
      (fun j => outside hS (axialUnit hν) (a i) (Y j)) (X i)) (U : Filter ℕ)
      (𝓝 (adjoint (synth e (outer s ∘ Y)) w)) := by
    rw [dual_apply]
    simp only [Eliminate.Wall.row_apply]
    refine tendsto_finsetSum Finset.univ fun j _ => Tendsto.smul_const ?_ (e j)
    have ht := hP (Window.exterior hS (axialUnit hν) c hd' han (Y j))
    have hi : ⟪P.val,Window.ambient Q _ (Y j)⟫ = ⟪outer s (Y j),w⟫ :=
      (Letter.Packet.Field.Radial.pairing s 0 unit P ⟨_,Window.outer_mem s (Y j)⟩).trans
        (real_inner_comm _ _)
    rw [← show ⟪P.val,Window.ambient Q _ (Y j)⟫ = ⟪(outer s ∘ Y) j,w⟫ from hi]
    exact ht.congr fun i => integral_congr_ae (.of_forall fun σ => mul_comm _ _)
  obtain ⟨l,hl₁,hl₂,hl₃⟩ := extract hU hrow hmir
  exact ⟨l,w,hl₁,hB,hl₂,hl₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height
end
