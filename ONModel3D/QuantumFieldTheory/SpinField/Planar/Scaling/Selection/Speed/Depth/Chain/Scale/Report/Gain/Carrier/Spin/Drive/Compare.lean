module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Apply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Feedback.Running.Near
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the horizon and clipping order before any spatial cost.
The same two potential families yield the feedback improvement
and the small two-moment representative. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive

open NonGaussian Filter Real MeasureTheory Reference
open Feedback (Comparison NearBound improve_of_available)
open Sweep (prepare)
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

theorem Source.comparison {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}
    (src : Source β U l w p q f g) (builder : Builds I β l₀ q₀ hfix hh₀ h₀ hN γ₀)
    (test : Testable.{u} ν η L₀ C₁)
    (sensor : ∃ ω > (0:ℝ), ∀ d > (0:ℝ), ∃ A₀ > (0:ℝ), Bounds ν η' L' k m ω d A₀)
    (ha : Available ν hc ε l w q) (ho : (0:Site) ∉ U.cell) (hm : 0 < m) (hε : ε ≤ min η η')
    (hκ : 0 < κ) (hv : Lower v κ) (hp : Track l w U v p κ) (hq : Track l w U v q κ)
    (hq₀ : q = Report.layers q₀) (hw : PositiveScale l₀ w) (hr : Reserve l₀ w)
    (hl : l ≤ l₀) (ht : l₀ ≤ atTop) (hM : 0 < M) (hk : 2 ≤ k)
    (hC₁ : 0 < C₁) (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (C₀ : ℝ) :
    Comparison γ₁ C₀ k l w M E p q (family β f) (family β g) := by
  intro B _ γ hγ
  obtain ⟨ρ,hρ,ρ₀,hρ₀,hbuild⟩ := builder k hk
  obtain ⟨ω,hω,hsensor⟩ := sensor
  have hc' : 0 < -log ρ := neg_pos.mpr (Real.log_neg hρ.1 hρ.2)
  let γ' := min (min γ γ₁) (min γ₀ (min ω (-log ρ)/2))
  have hg : 0 < γ' := lt_min (lt_min hγ hγ₁) (lt_min hγ₀ (half_pos (lt_min hω hc')))
  have hg' : γ' < min ω (-log ρ) := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self (lt_min hω hc'))
  obtain ⟨R,hR⟩ := exists_nat_ge (max (B+max C₀ 1) (max (2*C₁) (8/(γ'/2))))
  obtain ⟨hR₀,hR⟩ := max_le_iff.mp hR
  obtain ⟨hR₁,hR⟩ := max_le_iff.mp hR
  have hR₂ : 8 ≤ γ'/2*R := by
    rw [mul_comm]
    exact (div_le_iff₀ (half_pos hg)).mp hR
  have hR' : 0 < R := (Nat.cast_pos (α := ℝ)).mp ((mul_pos two_pos hC₁).trans_le hR₁)
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have hu : (1:ℝ) ≤ width m := by exact_mod_cast Stress.Fixed.Construction.Mesh.Root.Block.width_pos m
  obtain ⟨N₀,hclip⟩ := Sweep.clipping R hu hρ₀
  obtain ⟨d',hd',b,hb,D₀,hD₀,u₀,J₀,hinput⟩ := src.inputs hκ hp hq hw' E hM k N₀ (by omega)
  obtain ⟨d₀,hd₀,D,hD,hfin⟩ := src.finite (X := X) k (by omega) hκ hp hq hw' hM
  obtain ⟨d,hd,hdd,D',hD',S,hS,C,hC,prod⟩ := hbuild N₀ d' hd' b hb d₀ hd₀
  obtain ⟨A₀,hA₀,bound⟩ := hsensor d hd
  obtain ⟨a₀,hal⟩ := Sweep.allowance I R m u₀ hD' hρ hg.le
  refine ⟨d,hd,D,hD,a₀,max J₀ (2*k),max (size R) (2*C₁),?_⟩
  intro σ hσ J hJ B' hB' a L n δ hδ
  have hy : PositiveScale (Gain.sample l w M L) (input E p q σ) :=
    price_power (Gain.price_scale hp hq hw' E M L) hσ.1
  exact prod.output (a := a) (L := L) test bound ha ho hm hε hκ hv hp hq hq₀ src.right.homogeneous
    hw hr hl ht hM hk ((le_max_right _ _).trans hJ) hR' hR₀ hR₁ hR₂ hC hC₁
    ((le_max_right _ _).trans hB') hd hD hD' hA₀ hρ le_rfl hg
    ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _))
    ((min_le_left _ _).trans (min_le_left _ _)) hg' hσ hal
    ((hclip hy D₀ hD₀ S hS.le).mono fun _ h i _ => h i)
    (hinput R σ hσ J ((le_max_left _ _).trans hJ) B' ((le_max_left _ _).trans hB') a L)
    (hfin d hdd R σ hσ E L) n δ hδ

theorem improve (hν : IsFreeBoundaryState betaChi ν) :
    ∃ ε₀ > (0:ℝ), ∀ {A I : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      [Nonempty A] [Fintype I] {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      {m N M : ℕ} {U : Channel (width m) A} (hc : Meet.Mixing.Interior U)
      {l l₀ : Filter ℕ} {w : ℕ → ℝ} {p : ℕ → ℤ → Letters A} {q : ℕ → Letters A}
      {E : Detector A X} {v : Letters A} {hfix : U.push v = v} {hh₀ : Homogeneous v}
      {h₀ : ∀ S x, 0 < entries v S x} {hN : E.sites ⊆ box N}
      {β : Group3 →* Equiv.Perm A} {ε κ γ₀ : ℝ} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ},
      Builds I β l₀ q hfix hh₀ h₀ hN γ₀ → 0 < γ₀ → ε ≤ ε₀ →
      Available ν hc ε l w (Report.layers q) → (0:Site) ∉ U.cell → 0 < m →
      0 < κ → Lower v κ → Track l w U v p κ → Track l w U v (Report.layers q) κ →
      PositiveScale l₀ w → Reserve l₀ w → l ≤ l₀ → l₀ ≤ atTop → 0 < M →
      Source β U l w p (Report.layers q) f g →
        Improve l w M E p (Report.layers q) ∧
        NearBound l w M p (Report.layers q) (family β f) (family β g) := by
  obtain ⟨η,hη,L,C₁,hC₁,test⟩ := prepare.{u} hν
  obtain ⟨η',hη',L',hb⟩ := Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.bounds hν
  obtain ⟨η₀,hη₀,γ₁,C₀,hpos,hi⟩ := improve_of_available.{u} hν
  refine ⟨min (min η η') η₀,lt_min (lt_min hη hη') hη₀,?_⟩
  intro A I _ _ _ _ _ X _ _ _ m N M U hc l l₀ w p q E v hfix hh₀ h₀ hN β ε κ γ₀ f g
    builder hg hε ha ho hm hκ hv hp hq hw hr hl ht hM src
  have hw' : PositiveScale l w := ⟨hw.pos.filter_mono hl,hw.zero.mono_left hl⟩
  have hpr := Gain.price_scale hp hq hw' E M
  have hcompare (k : ℕ) (hk : 2 ≤ k) :
      Comparison (γ₁ k) (C₀ k) k l w M E p (Report.layers q) (family β f) (family β g) := by
    obtain ⟨ω,hω,hs⟩ := hb k hk
    exact src.comparison builder test (L' := L') (η' := η') ⟨ω,hω,hs m⟩ ha ho hm
      (hε.trans (min_le_left _ _)) hκ hv hp hq rfl hw hr hl ht hM hk hC₁ hg (hpos k hk).1 _
  exact ⟨hi hc ho ha (hε.trans (min_le_right _ _)) hm hκ hw' hM E hp hq
    (fun k hk => (hcompare k hk).localData hpr),
    (hcompare 2 le_rfl).nearBound hw' hM hpr⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive
