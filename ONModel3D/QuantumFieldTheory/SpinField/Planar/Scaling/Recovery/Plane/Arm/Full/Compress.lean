module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Operator
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Balance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row.Omit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Margin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Predict.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading

/-! A diagonal of the finite samples that does not read an open window
compresses to a magnetic multiplier outside this window. Its digits may
depend on the box and on the depth of the sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal

open Critical Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Plane.Bridge (Config)
open Light.Plane (nested nested_le eventually_nested origin localNet Hilbert)
open Scaling.Equator.Contact.Outer.Multiply
open Light.Recover (pullback pullback_inner)
open Light.Ultra (vector operator norm_vector)
open Hole (Reading)
open Recovery.Plane.Embedding (j j_realize realVector)
open Recovery.Block.Refresh (clip clip_bound clip_eq measurable_clip)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

private theorem vector_eq_of_error {E : ℕ → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] {U : Ultrafilter ℕ} (x y : Light.Ultra.sections E)
    (h : Tendsto (fun i => ‖x.val i - y.val i‖) U (𝓝 0)) : vector U x = vector U y := by
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
  exact tendsto_nhds_unique (norm_vector U (x - y)) h

section whole

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

/-- Physical vectors only see the row limits of the diagonal. -/
theorem whole (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (c : ℕ → Reading)
    (hc : Tendsto (fun i => ‖(c i).lattice ν - Full.limit ν W i f hf‖) U (𝓝 0)) :
    pullback (Light.Plane.realize hν (nested_le U hW) ht) (Law.op (nested U W) f hf)
        (origin hν (nested_le U hW) ht) =
      pullback (Light.Plane.realize hν (nested_le U hW) ht) (Magnetic.op (nested U W) c)
        (origin hν (nested_le U hW) ht) := by
  apply ext_inner_left ℂ
  intro x
  let B := Light.Plane.embed hν (nested_le U hW)
  have hv : B (vector U (Light.Plane.vacuum ν)) = vector (nested U W) Light.Wave.state :=
    Light.Plane.embed_vacuum hν (nested_le U hW)
  rw [pullback_inner, pullback_inner, Light.Plane.realize_origin, Magnetic.op,
    Reading.multiplier_state, ← Reading.embed_latticeSeq hν (nested_le U hW) c,
    ← Light.Plane.embed_toWhole hν hW ht x, LinearIsometry.inner_map_map, ← hv, Law.op,
    ← pullback_inner, Light.Plane.genuine_pullback hν hW, Light.Ultra.operator_vector]
  apply congrArg (inner ℂ _)
  refine (vector_eq_of_error _ _ ?_).symm
  exact hc

end whole

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => Strong.Mesh.field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "V" => nested U W
local notation "v₀" => nested_le U hW
local notation "τ" => ht.mono_left hu
local notation "P" => Light.Plane.realize hν v₀ τ
local notation "Ω" => origin hν v₀ τ
local notation "N" => localNet hν v₀ τ
local notation "J" => j r hν hS ha hl hn hu v₀ ht he
local notation "D₀" => net P N J

/-- An arbitrary exterior diagonal has the same physical compression as a
magnetic multiplier of the exterior record. -/
theorem compress {X : Set ℂ} (hX : IsOpen X) (hx : X.Nonempty) (hb : Bornology.IsBounded X)
    (hreg : Regular ρ ν μ π G a X) (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)
    (ho : Law.Outside V a X f) :
    ∃ b ∈ side ρ π G a U X, pullback P (Law.op V f hf) = pullback P (Magnetic.op V b) ∧
      Reduces P D₀ (Magnetic.op V b) := by
  classical
  have hrow := eventually_nested.mp ho
  have hc (i : ℕ) : ∃ c : Reading,
      ((∀ᶠ q : ℕ × ℕ in W, ∀ x y : Law.Words (i, q), Light.Wave.rest (Law.bits a X (i, q)) x =
        Light.Wave.rest (Law.bits a X (i, q)) y → f (i, q) x = f (i, q) y) →
        ∀ k ∈ c.s, Contact.planePosition (a i) k.1 ∉ X) ∧
      ‖c.lattice ν - Full.limit ν W i f hf‖ < 1 / ((i : ℝ) + 1) := by
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    by_cases h : ∀ᶠ q : ℕ × ℕ in W, ∀ x y : Law.Words (i, q),
      Light.Wave.rest (Law.bits a X (i, q)) x = Light.Wave.rest (Law.bits a X (i, q)) y →
        f (i, q) x = f (i, q) y
    · obtain ⟨c, hs, hc⟩ := Full.approximate_outside hν hW a (.inl hb) i f hf h hi
      exact ⟨c, fun _ => hs, hc⟩
    · obtain ⟨c, hc⟩ := Full.approximate hν hW i f hf hi
      exact ⟨c, fun h' => absurd h' h, hc⟩
  choose c hs hce using hc
  have hstay : ∀ᶠ i in U, ∀ k ∈ (c i).s, Contact.planePosition (a i) k.1 ∉ X :=
    hrow.mono fun i hi => hs i hi
  have hzero := whole hν hW τ f hf c ((squeeze_zero (fun _ => norm_nonneg _) (fun i => (hce i).le)
    tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hu)
  obtain ⟨y₀, hy₀⟩ := Margin.magnetic r hν hS ha hl hn hu hW ht he c
  obtain ⟨x, hx₀, hxJ, hxb, hp, _⟩ := Action.weak_record r hν hS ha hl hn hu v₀ hreg c hstay
  have hyx : y₀ = realVector x hx₀ := by
    apply ext_inner_left ℂ
    intro y
    rw [← hp y, ← (J).inner_map_map, hy₀, pullback_inner, Light.Plane.realize_origin, Magnetic.op,
      Reading.multiplier_state, j_realize]
  let F := clip ∘ hxJ.mk x
  have hFm : Measurable[Footprint.J μ (closure X)ᶜ] F :=
    measurable_clip.comp hxJ.stronglyMeasurable_mk.measurable
  have hxF : ⇑x =ᵐ[μ.toMeasure] F := by
    filter_upwards [hxJ.ae_eq_mk, hxb] with φ h h'
    rw [h] at h'
    exact h.trans (clip_eq h').symm
  obtain ⟨b, hbs, hsq⟩ := Predict.recover r hν hS ha hl hn hreg hFm fun φ => clip_bound _
  obtain ⟨w, hw, hxw⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp hx₀
  let F' := clip ∘ w
  have hxF' : ⇑x =ᵐ[μ.toMeasure] F' := by
    filter_upwards [hxw, hxb] with φ h h'
    rw [h] at h'
    exact h.trans (clip_eq h').symm
  have hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - F' (G ξ))^2 ∂ρ) U (𝓝 0) := by
    refine (hsq.limit.mono_left hu).congr fun i => integral_congr_ae ?_
    filter_upwards [r.field.quasiMeasurePreserving.ae_eq_comp (hxF.symm.trans hxF')] with ξ hξ
    change ((b i).value (π i ξ) - F (G ξ))^2 = _
    rw [show F (G ξ) = F' (G ξ) from hξ]
  have hside : b ∈ side ρ π G a U X := ⟨.of_forall fun i k hk => hbs i k hk, F',
    measurable_clip.comp hw.measurable, fun _ => clip_bound _, hlim⟩
  have hred : Reduces P D₀ (Magnetic.op V b) := exterior r hν hS ha hl hn hu hW ht he hX hx
    hside.1 (measurable_clip.comp hw.measurable) (fun _ => clip_bound _) hlim
  have hvec : ⇑(realVector x hx₀).val =ᵐ[μ.toMeasure] fun φ => (F' φ : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp' x).trans (hxF'.fun_comp Complex.ofRealCLM)
  have hact : pullback P (Magnetic.op V b) Ω = J (realVector x hx₀) := by
    apply pullback_vector
    rw [Light.Plane.realize_origin, Magnetic.op, Reading.multiplier_state, j_realize]
    exact Action.represented_along r hν hS ha hl hn hu v₀ b (realVector x hx₀) hvec hlim
  have hdense : Dense {y : Hilbert hν v₀ τ | ∃ A ∈ N X, y = A Ω} := by
    intro y
    refine closure_mono ?_ (Physical.cyclic hν hS ha hl hn hu hW ht he X hX hx y)
    rintro _ ⟨A, rfl⟩
    exact ⟨A.val, A.property, rfl⟩
  refine ⟨b, hside, orbit_ext (Law.remote hν hW τ he hX hb f hf ho)
    (remote hν hW τ he hX hb hside.1) hdense ?_, hred⟩
  rw [hzero, hact, ← hyx, hy₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Diagonal
end
