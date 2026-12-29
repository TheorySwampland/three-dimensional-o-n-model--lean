module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Prediction
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Wall
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length

/-! The same bounded readings evaluated on the lattice field. Their
predictions are bounded on every wall, and their pairings converge
with the magnetic law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window

open Critical MeasureTheory Filter NonGaussian QFTInfra.Foundation Stress.Fixed
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field.Radial (System)
open Letter.Packet.Field.Plane (chamber remote)
open Recovery.Layer.Match.Sphere (unit)
open Recovery.Plane (Realization exists_realization pairing)
open Recovery.Strong.Mesh (field)
open Recovery.Separation.Transfer (Square)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate.Wall (Test Outer channel channel_entry)
open ContinuousLinearMap (adjoint)
open Stress.Fixed.Construction (freeCube prediction_le_integral)
open scoped Topology Classical RealInnerProductSpace

variable {S : LatticeFamily} (hS : IsRawField S) (z : Spacing → Spacing)

include hS in
theorem lattice_bounded (a : Spacing) {V : Set (Point 2)} (X : readings V) :
    IsBoundedObservable (X.val ∘ field S z a) := by
  obtain ⟨C,hC⟩ := X.property.2.1
  exact ⟨(measurable X).comp (lattice_scaled hS z a).1,C,fun σ => hC _⟩

def outside (a : Spacing) {V : Set (Point 2)} (Y : readings V) : Outer :=
  ⟨Y.val ∘ field S z a,lattice_bounded hS z a Y⟩

/-- Before the ball fits in the cube the template is set to zero. -/
def inside (a : Spacing) (r : ℕ) {V : Set (Point 2)} (X : readings V) : Test r :=
  if h : DependsOn (X.val ∘ field S z a) (box r : Set Site) then
    ⟨X.val ∘ field S z a,lattice_bounded hS z a X,h⟩ else 0

theorem inside_val {a : Spacing} {r : ℕ} {c : Spacing} (h : c.val ≤ a.val * r)
    (X : readings (chamber 0 c)) : (inside hS z a r X).val = X.val ∘ field S z a := by
  have hd : DependsOn (X.val ∘ field S z a) (box r : Set Site) := by
    refine (Recovery.Strong.Magnetic.local_lattice hS z a X.property.1).mono fun x hx => ?_
    change Critical.Interaction.radius (Recovery.location a x - 0) < c.val at hx
    rw [sub_zero] at hx
    rw [Finset.mem_coe,mem_box_norm,pi_norm_le_iff_of_nonneg (Nat.cast_nonneg r)]
    intro j
    have hc := (norm_le_pi_norm (Recovery.location a x) j).trans (Collision.norm_le_radius _)
    rw [Real.norm_eq_abs,Recovery.location,abs_mul,abs_of_pos a.property] at hc
    have ht := le_of_mul_le_mul_left ((hc.trans hx.le).trans h) a.property
    rwa [Int.norm_eq_abs]
  rw [inside,dite_eq_left hd]

theorem price {κ : Type} [Fintype κ] {V : Set (Point 2)} (X : κ → readings V) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (a : Spacing) (r : ℕ), 0 < r →
      ∑ j, prediction (inside hS z a r (X j)).val r ≤ A := by
  choose C hC using fun j => (X j).property.2.1
  have h₀ (j : κ) : 0 ≤ C j := (abs_nonneg _).trans (hC j 0)
  refine ⟨∑ j, C j,Finset.sum_nonneg fun j _ => h₀ j,fun a r hr => Finset.sum_le_sum fun j _ => ?_⟩
  have hb (σ : SpinConfiguration 2) : |(inside hS z a r (X j)).val σ| ≤ C j := by
    unfold inside
    split_ifs with h
    · exact hC j _
    · exact (abs_zero (α := ℝ)).trans_le (h₀ j)
  have hm := (inside hS z a r (X j)).property.1.1
  have hi : Integrable (inside hS z a r (X j)).val (freeCube r).toMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable (C j) (.of_forall hb)
  refine (prediction_le_integral hr hm hi).trans ?_
  refine (integral_mono hi.abs (integrable_const (C j)) hb).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {μ : FieldLaw 2} {a : ℕ → Spacing}
    {V V' : Set (Point 2)}

theorem coupled {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    (q : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i))) (X : readings V) :
    Square ρ (fun n => (X.val ∘ field S z (a n)) ∘ π n) (X.val ∘ G) :=
  ⟨memLp X ρ q.field.measurable,
    fun n => memLp X ρ ((q.measurable n).comp (q.mesh n).measurable),
    X.property.2.2 Ξ ρ _ G (fun n => (q.measurable n).comp (q.mesh n).measurable)
      q.field.measurable q.limit⟩

include hS in
theorem pair_limit (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (X : readings V) (Y : readings V') :
    Tendsto (fun n => ∫ σ, Y.val (field S z (a n) σ) * X.val (field S z (a n) σ) ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, Y.val ω * X.val ω ∂μ.toMeasure)) := by
  obtain ⟨ρ,hρ,π,G,q⟩ := exists_realization (ν := ν) hS hl
  have ht := pairing (coupled z q Y) (coupled z q X)
  have hm := (measurable Y).mul (measurable X)
  have he := integral_map q.field.measurable.aemeasurable
    (hm.aestronglyMeasurable (μ := ρ.map G))
  rw [q.field.map_eq] at he
  rw [show (∫ ω, Y.val ω * X.val ω ∂μ.toMeasure) = _ from he]
  refine ht.congr fun n => ?_
  have hn := integral_map (q.mesh n).measurable.aemeasurable
    ((hm.comp (q.measurable n)).aestronglyMeasurable (μ := ρ.map (π n)))
  rw [(q.mesh n).map_eq] at hn
  exact hn.symm

variable {Q : FieldLaw 2} {Δ : ℝ} {W : Submodule ℝ (space Q Δ)} [FiniteDimensional ℝ W]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ W) (s : System Q Δ) {c : Spacing}

theorem channel_limit (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 (normalizedLaw Q)))
    {r : ℕ → ℕ} (hr : ∀ᶠ n in atTop, c.val ≤ (a n).val * r n) (hc : c.val ≤ 1)
    (X : κ → readings (chamber 0 c)) (Y : κ → readings (remote 0 unit)) :
    Tendsto (fun n => channel e ν (fun j => inside hS z (a n) (r n) (X j))
        (fun i => outside hS z (a n) (Y i))) atTop
      (𝓝 ((adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc ∘ X)))) := by
  let C (n : ℕ) := channel e ν (fun j => inside hS z (a n) (r n) (X j))
    (fun i => outside hS z (a n) (Y i))
  let T := (adjoint (synth e (outer s ∘ Y))).comp (synth e (inner s hc ∘ X))
  change Tendsto C atTop (𝓝 T)
  have he (i j : κ) : Tendsto (fun n => ⟪e i,C n (e j)⟫) atTop (𝓝 ⟪e i,T (e j)⟫) := by
    simp only [C,channel_entry,T,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right,synth_basis,Function.comp_apply]
    rw [pair s hc,L2.inner_def]
    have hh := pair_limit hS z hl (X j) (Y i)
    have hi : (∫ ω, ⟪ambient Q _ (Y i) ω,ambient Q _ (X j) ω⟫ ∂(normalizedLaw Q).toMeasure) =
        ∫ ω, (Y i).val ω * (X j).val ω ∂(normalizedLaw Q).toMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [ambient_ae Q (Y i),ambient_ae Q (X j)] with ω hy hx
      rw [hy,hx,Real.inner_apply]
    rw [hi]
    refine hh.congr' (hr.mono fun n hn => ?_)
    change _ = ∫ σ, (outside hS z (a n) (Y i)).val σ *
      (inside hS z (a n) (r n) (X j)).val σ ∂ν.toMeasure
    rw [inside_val hS z hn]
    rfl
  have ht := tendsto_finsetSum Finset.univ fun j (_ : j ∈ (Finset.univ : Finset κ)) =>
    tendsto_finsetSum (Finset.univ : Finset κ) fun i _ =>
      (he i j).smul_const (InnerProductSpace.rankOne ℝ (e i) (e j))
  rw [Eliminate.Sample.operator_eq e T]
  exact ht.congr fun n => (Eliminate.Sample.operator_eq e (C n)).symm

/-- An outer template is an exterior reading in every realization. -/
def exterior {Ξ : Type} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {N : ℕ → ℕ} {t : ℝ}
    (q : Realization ρ ν.toMeasure (normalizedLaw Q) π G (fun i => field S z (a i)))
    (ht : t < 1/4) (hN : Tendsto (fun i => (a i).val * (N i : ℝ)) atTop (𝓝 t))
    (Y : readings (remote 0 unit)) : Eliminate.Origin.Reading ρ (normalizedLaw Q) π G N where
  value n := Y.val ∘ field S z (a n)
  bounded n := lattice_bounded hS z (a n) Y
  bound := by
    obtain ⟨C,hC⟩ := Y.property.2.1
    exact ⟨C,fun n σ => hC _⟩
  outside := by
    filter_upwards [Eliminate.Origin.Probe.remote_outside (R := unit) le_rfl ht hN] with n hn
    exact (Recovery.Strong.Magnetic.local_lattice hS z (a n) Y.property.1).mono hn
  magnetic := ambient Q _ Y
  strong := by
    have h := coupled z q Y
    have he := q.field.quasiMeasurePreserving.ae_eq_comp (ambient_ae Q Y)
    refine ⟨(memLp_congr_ae he).mpr h.fixed,h.varying,h.limit.congr fun n => ?_⟩
    refine integral_congr_ae ?_
    filter_upwards [he] with ξ hξ
    rw [show (⇑(ambient Q _ Y) ∘ G) ξ = (Y.val ∘ G) ξ from hξ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Window
end
