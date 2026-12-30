module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Lower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Depth

/-! The actual report and its next step have the same positive
floor and the same limiting law throughout the measured windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report (layers moving Track)
open Recovery.Layer.Match Recovery.Letter
open UniqueCFT.Report (Law)
open scoped Topology

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable [MeasurableSingletonClass A] {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {J : Type} [Fintype J] {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {p : RealTest} {Q : FieldLaw 2} {H : ℝ → ℝ} {β : ℝ}

theorem physical (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (u : Rule hν hS h hψ freq δ τ g m z t U) (hm : 0 < m)
    {B C χ : ℝ} (hU : Approximation (Normalize.table J t (Tag.channel e R freq)) B C χ U)
    (ha : ∀ᶠ n in axis ν S p Q m L, accepted ν g m z t L n)
    {v : Letters (A × Tag.Bits)}
    (hfix : (Lookup.channel ψ f g m z U).push v = v)
    (hl : ∀ B x, Tendsto (fun n => entries (letters hν S h ψ freq g m z t U L n) B x)
      (axis ν S p Q m L) (𝓝 (entries v B x)))
    (F : Detector (A × Tag.Bits) X) :
    let s₀ := Real.log (width L)
    let ℓ := Real.log (width m)
    let l := axis ν S p Q m L
    let K := Lookup.channel ψ f g m z U
    let q := letters hν S h ψ freq g m z t U L
    let Y := layers q
    let d := Layer.displacement F Y
    ∃ (G : ℝ → ℝ) (κ : ℝ), 0 < κ ∧ Lower v κ ∧ Envelope G ℓ ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      (∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] d) ∧
      let w := Speed.cost G β s₀ ℓ
      let a := Radial.Measured.cost d w 1
      Uniform l w 2 ∧ Reserve l w ∧ Meet.PositiveScale l a ∧ Reserve l a ∧
      (∀ {l'}, l' ≤ l → ∀ k, Track l' a K v (fun n => Y (n+k)) κ) ∧
      ∀ ξ : ℝ, β < ξ → ∃ D : ℕ → ℝ, Common l w D ∧ Common l a D ∧
        (∀ᶠ n in l, D n ≤ (time s₀ ℓ n)^ξ) ∧
        ∀ n m, D n ≤ (Nat.dist n m : ℝ) + D m := by
  intro s₀ ℓ l K q Y d
  obtain ⟨κ,hκ,hq,hv'⟩ := common_lower hν S h ψ freq g m z t hU
  obtain ⟨G,_,he,hb,⟨r,hr,hr'⟩,hu,hres,hscale,hD⟩ :=
    Lookup.depth hν hS hp hH hβ hβ' hv u hm ha F
  let w := Speed.cost G β s₀ ℓ
  let d' := fun n => F.read (q (n+1)) - F.read (q n)
  have hs : d = d' := Chain.Scale.Report.step q F
  rw [hs]
  have hd : Tendsto d' l (𝓝 0) := (hr.mono_left (show l ≤ atTop from inf_le_left)).congr' hr'
  have hw : ∀ n, 0 < w n := fun n =>
    add_pos_of_nonneg_of_pos (he.nonneg _) (error_pos _ _)
  have ht : Tendsto w l (𝓝 0) := (he.tendsto_cost s₀ (log_width hm) hβ).mono_left inf_le_left
  have hrw : Reserve l (Radial.Measured.cost d' w 1) := fun P hP =>
    (Chain.Scale.Cap.window hw ht hd Nat.one_pos).trans_isLittleO (hres P hP)
  refine ⟨G,κ,hκ,hv' v hfix,he,hb,⟨r,hr,hr'⟩,hu,hres,hscale,hrw,?_,hD⟩
  intro l' hl' k
  refine moving hscale hrw hl' (hq L) hl ?_ k
  filter_upwards [ha] with n hn
  unfold letters
  rw [run,ite_eq_left hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
