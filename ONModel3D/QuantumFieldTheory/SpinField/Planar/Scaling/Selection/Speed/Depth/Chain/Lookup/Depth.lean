module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Depth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Column

/-! Every finite detector on the running lattice letters has a
step tending locally to zero. At each nearby cluster point the
same restart rule has a limit, possibly depending on that point. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (one combine)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A]
    {q r m L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t Δ : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}

open Reference
open Chain.Scale.Cap (extend common positiveScale)

variable [MeasurableSingletonClass A] {p : RealTest} {Q : FieldLaw 2} {w : ℕ → ℝ}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem detector (u : Rule hν hS h hψ freq δ τ g m z t U)
    (hp : p ≠ 0) (hm : 0 < m)
    (hw : Meet.PositiveScale atTop w)
    (hr : ∀ μ, Reserve (axis ν S p μ m L) w)
    (ha : ∀ᶠ n in axis ν S p Q m L, accepted ν g m z t L n)
    (D : Detector (A × Tag.Bits) X) :
    let q := letters hν S h ψ freq g m z t U L
    ∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧
      r =ᶠ[axis ν S p Q m L] fun n => D.read (q (n+1)) - D.read (q n) := by
  intro q
  refine Chain.Scale.Cap.extend hν hS hp (log_width hm) ha ?_
  intro μ hμ hne hallowed
  let l := axis ν S p μ m L
  have hw' : Meet.PositiveScale l w :=
    ⟨hw.pos.filter_mono inf_le_left,hw.zero.mono_left inf_le_left⟩
  have hback (k : ℕ) : Tendsto (fun n => n-k) l l := by
    have he : (fun n => n-k) = move (-(k:ℤ)) := by
      funext n
      unfold move
      omega
    rw [he]
    exact Reserve.move hw' (hr μ) _
  obtain ⟨c,hc⟩ := joint_neBot hν hS hp hμ
  obtain ⟨T,hT⟩ := u.limit hp hμ hc hm L hback hallowed
  have he : Tendsto (fun n => entries (q n)) l (𝓝 T) :=
    tendsto_pi_nhds.mpr fun V => tendsto_pi_nhds.mpr fun v => (hT V v).1
  have hs : Tendsto (fun n => D.read (q n)) l (𝓝 (D.eval T)) :=
    (D.continuous_eval.tendsto T).comp he
  have hs' := hs.comp (Reserve.move hw' (hr μ) 1)
  simpa only [Function.comp_apply,move_one,sub_self] using hs'.sub hs

open Radial

variable {H : ℝ → ℝ} {β : ℝ}

theorem depth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hH : Envelope H 1) (hβ : 0 < β) (hβ' : β < 1)
    (hv : ∀ i, Bound H β (measurement ν S p i ∘ spacing))
    (u : Rule hν hS h hψ freq δ τ g m z t U) (hm : 0 < m)
    (ha : ∀ᶠ n in axis ν S p Q m L, accepted ν g m z t L n)
    (F : Detector (A × Tag.Bits) X) :
    let s₀ := Real.log (width L)
    let ℓ := Real.log (width m)
    let l := axis ν S p Q m L
    let q := letters hν S h ψ freq g m z t U L
    let d := fun n => F.read (q (n + 1)) - F.read (q n)
    ∃ G : ℝ → ℝ, (∀ᶠ t in atTop, H t ≤ G t) ∧ Envelope G ℓ ∧
      (∀ i, Bound G β (measurement ν S p i ∘ spacing)) ∧
      (∃ r : ℕ → X, Tendsto r atTop (𝓝 0) ∧ r =ᶠ[l] d) ∧
      let w := cost G β s₀ ℓ
      let a := Measured.cost d w 1
      Uniform l w 2 ∧ Reserve l w ∧ Meet.PositiveScale l a ∧
      ∀ ξ : ℝ, β < ξ → ∃ D : ℕ → ℝ, Common l w D ∧ Common l a D ∧
        (∀ᶠ n in l, D n ≤ (time s₀ ℓ n)^ξ) ∧
        ∀ n m, D n ≤ (Nat.dist n m : ℝ) + D m := by
  intro s₀ ℓ l q d
  have hℓ : 0 < ℓ := log_width hm
  obtain ⟨G, hg, hen, hb, hdepth⟩ := Smooth.depth hν hS hp hH hβ hβ' hv
  let w := cost G β s₀ ℓ
  have hG := hen ℓ hℓ
  have hw : ∀ n, 0 < w n := fun n =>
    add_pos_of_nonneg_of_pos (hG.nonneg (time s₀ ℓ n)) (error_pos _ _)
  have ht : Tendsto w atTop (𝓝 0) := hG.tendsto_cost s₀ hℓ hβ
  have hr (μ : FieldLaw 2) : Reserve (axis ν S p μ m L) w :=
    (hdepth μ s₀ ℓ hℓ).2.1
  obtain ⟨r, hr₀, hre⟩ := Lookup.detector (w := w) u hp hm ⟨.of_forall hw, ht⟩ hr ha F
  have hl : l ≤ atTop := inf_le_left
  have hwt := ht.mono_left hl
  have hd : Tendsto d l (𝓝 0) := (hr₀.mono_left hl).congr' hre
  obtain ⟨hu, hreserve, hD⟩ := hdepth Q s₀ ℓ hℓ
  refine ⟨G, hg, hG, hb, ⟨r, hr₀, hre⟩, hu, hreserve,
    positiveScale hw hwt hd Nat.one_pos, ?_⟩
  intro ξ hξ
  obtain ⟨D, hD, htime, hlip⟩ := hD ξ hξ
  exact ⟨D, hD, common hD hw hwt hd Nat.one_pos, htime, hlip⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
end
