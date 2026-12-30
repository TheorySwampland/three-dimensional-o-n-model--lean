module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Allowance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the physical expansion to arbitrary controlled samples.
Restriction to the samples for which the estimates apply allows
all histories to be chosen simultaneously. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open Filter Real MeasureTheory Reference
open Selection.Meet (PositiveScale depth)
open Selection.Meet.Reading (positive)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gain.Interior (Available)
open Sweep (Testable Allowance)
open Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor (Bounds)
open scoped Classical Topology

universe u

variable {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype I] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {N m M k N₀ R a₀ J a u₀ L₀ L' : ℕ} {U : Channel (width m) A} {E : Detector A X}
    {v : Letters A} {hfix : U.push v = v} {hh₀ : Homogeneous v} {h₀ : ∀ S x, 0 < entries v S x}
    {hN : E.sites ⊆ box N} {β : Group3 →* Equiv.Perm A} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hc : Meet.Mixing.Interior U}
    {l l₀ : Filter ℕ} {w : ℕ → ℝ} {p q : ℕ → ℤ → Letters A} {q₀ : ℕ → Letters A}
    {F G : ℕ → ℤ → ∀ r, Word A r → ℝ}
    {d D d' D' D₀ b η η' ε ω c κ ρ ρ₀ S C A₀ C₀ C₁ B B' L γ γ₀ γ₁ γ' σ : ℝ}

theorem Produces.output (prod : Produces I β l₀ q₀ hfix hh₀ h₀ hN k N₀ ρ ρ₀ d D' d' b S C γ₀)
    (test : Testable.{u} ν η L₀ C₁) (bound : Bounds ν η' L' k m ω d A₀)
    (ha : Available ν hc ε l w q) (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min η η')
    (hκ : 0 < κ) (hv : Lower v κ) (hp : Track l w U v p κ) (hq : Track l w U v q κ)
    (hq₀ : q = Report.layers q₀) (hh : ∀ᶠ n in l, ∀ j, Homogeneous (q n j))
    (hw : PositiveScale l₀ w) (hr : Reserve l₀ w) (hl : l ≤ l₀) (ht : l₀ ≤ atTop)
    (hM : 0 < M) (hk : 2 ≤ k) (hJ : 2*k ≤ J) (hR : 0 < R)
    (hR₀ : B+max C₀ 1 ≤ R) (hR₁ : 2*C₁ ≤ R) (hR₂ : 8 ≤ γ'/2*R)
    (hC : 0 < C) (hC₁ : 0 < C₁) (hB : 2*C₁ ≤ B')
    (hd : 0 < d) (hD : 0 < D) (hD' : 0 < D') (hA₀ : 0 < A₀)
    (hρ : ρ ∈ Set.Ioo (0:ℝ) 1) (hc' : c ≤ -log ρ)
    (hγ : 0 < γ') (hγ₀ : γ' ≤ γ₀) (hγ₁ : γ' ≤ γ₁) (hγ' : γ' ≤ γ) (hγ₂ : γ' < min ω c)
    (hσ : σ ∈ Set.Ioc (0:ℝ) (3/4))
    (hal : Allowance I R m u₀ a₀ D' ρ γ')
    (hclip : ∀ᶠ s in Gain.sample l w M L, Clips m N₀ (3*depth (input E p q σ) R s+1)
      S D₀ ρ₀ (input E p q σ s))
    (hz : ∀ᶠ s in Gain.sample l w M L, controls E p q (2*J) a σ B' s →
      let y := input E p q σ (w := w) (L := L)
      let t := depth y R s
      Inputs β U (line q s t) (line (contrast p q F G) s t) k N₀ (3*t+1) d' b D₀
        (y s^(-(u₀:ℝ))) (y s))
    (hb : ∀ᶠ s in Gain.sample l w M L, let t := depth (input E p q σ) R s
      Relative.Budget k d D (3*t+1) (line p s t) (line F s t) ∧
      Relative.Budget k d D (3*t+1) (line q s t) (line G s t) ∧
      ∀ i ≤ 3*t+1, Decays (line q s t i) (2*k) d (2*D+D) (line (contrast p q F G) s t i)) :
    ∀ n : ℕ, ∀ δ > (0:ℝ), ∃ Z > (0:ℝ), ∀ᶠ s in Gain.sample l w M L,
      controls E p q (2*J) a σ B' s → Conclusion E p q F G k a₀ n B C₀ γ γ₁ d D σ δ Z s := by
  intro n δ hδ
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have hprice := Gain.price_scale hp hq hw' E M L
  have hyv : PositiveScale (Gain.sample l w M L) (input E p q σ) := price_power hprice hσ.1
  have hs := spans hw hr hl hM hprice hσ R
  have hprojection : Tendsto (fun s : Test w L => s.1.1) (Gain.sample l w M L) l :=
    tendsto_comap.comp (Gain.first l w M L)
  refine on_good (P := controls E p q (2*J) a σ B')
    (R := Conclusion E p q F G k a₀ n B C₀ γ γ₁ d D σ δ)
    ((hs.align ht).and (hprojection.eventually hh)) ?_
  intro ι l' _ f hf hctrl hpos
  let y i := input E p q σ (f i)
  let K := depth y R
  let a' i := origin (f i) (K i)
  let P i := line p (f i) (K i)
  let Q i := line q (f i) (K i)
  let V i := line (contrast p q F G) (f i) (K i)
  let x i := reading E p q (f i)
  have hy : PositiveScale l' y := ⟨hf.eventually hyv.pos,hyv.zero.comp hf⟩
  have hK := Sweep.growing hy hR
  have hspan : Spans l₀ l' a' K := hs.pull hf
  have hq' (s j) : Lower (Q s j) κ := hq.floor _ _
  have hh' (s j) : Homogeneous (Q s j) := (hpos s).2 _
  have heq (s) : Q s = fun i => q₀ (a' s+(i+1)) := by
    unfold Q
    rw [hq₀]
    exact line_layers _ _ _ (hpos s).1
  obtain ⟨hpay,hcoeff,hcost⟩ := hal hy
  have hP : 0 < 2*D+D := by positivity
  obtain ⟨H,M₀,L₁,he,ha',hu,hres⟩ := prod (a := a') (K := K) (p := Q) (V := V) (y := y)
    (B := fun i => y i^(-(u₀:ℝ))) (P := fun i => y i^(-(a₀:ℝ))) (D₀ := D₀) (T := 2*D+D)
    (fun i j => positive (hq' i j) hκ) hh' hγ hγ₀ hK hspan heq
    ((hf.eventually hz).mono fun i hi => hi (hctrl i))
    ((hf.eventually hb).mono fun i hi => hi.2.2)
    (by
      filter_upwards [hy.pos,hf.eventually hclip,hpay C hC.le] with i hi hclip' hpay'
      exact ⟨hi,Real.rpow_nonneg hi.le _,hclip',hpay'⟩)
  have hcap : ∀ᶠ i in l', 2*D+D ≤ y i^(-(a₀:ℝ)) ∧ y i^(-(a₀:ℝ)) ≤ y i^(-(a₀:ℝ)) ∧
      ∀ j ≤ 2*K i, (H i).expense D' ρ (y i) j ≤ y i^(-(a₀:ℝ)) := by
    filter_upwards [hcost _ hP.le,he] with i h₁ h₂
    exact ⟨h₁.1,le_rfl,h₁.2 h₂⟩
  have hx : ∀ᶠ i in l', ‖x i 0‖ ≤ 1 := by
    filter_upwards [hf.eventually (hprice.zero.eventually_le_const one_pos)] with i hi
    unfold x
    rw [reading_zero]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans hi
  obtain ⟨Z,hZ,hw₁⟩ := Sweep.compared (x := x) (p := P) (q := Q)
    (f := fun i => line F (f i) (K i)) (g := fun i => line G (f i) (K i))
    (a := a) (a₀ := a₀) (R := R) (H := H) (hh := hh') (h := fun i j => positive (hq' i j) hκ)
    (hN := hN) test bound hc hκ hq' hv ho hm hε hk hJ hd hD hD' hA₀ hP
    hρ hc' hγ hγ₂ hy rfl hR₂ hR₁ hx hu hres he ha' hcap hcoeff
    ((hf.eventually hb).mono fun i hi => ⟨hi.1,hi.2.1⟩)
    (fun t => (hf.eventually (measured ha hp hq hw' hM hR hσ hC₁ hB E L (max L₀ L')
      (2*J) a t)).mono fun i hi => hi (hctrl i)) n δ hδ
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hw₁,hf.eventually hb,hy.pos,hy.large] with i h₁ h₂ h₃ h₄
  exact Drive.output hγ' hγ₁ hR₀ hZ (f i) h₃ h₄ (hh' i) h₂.1 h₂.2.1 h₁.1 h₁.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
