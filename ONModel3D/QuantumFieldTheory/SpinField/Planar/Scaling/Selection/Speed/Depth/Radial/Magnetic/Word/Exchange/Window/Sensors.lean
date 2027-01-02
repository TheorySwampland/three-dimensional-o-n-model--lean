module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Axis.Contact
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Assembly.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Pair

/-! Use the same observed adjacent sensors for the two reference lower bounds, the normalized mixed sign and the signed projection table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real MeasureTheory NonGaussian Stress TreeJet WordJet PowerSeries
open Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready)
open Meet.Mixing (mean)
open Meet.Weight (start)
open Survey (Index thickness shell)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m G B k s j : ℕ} {ψ : RealTest} {e : Tag.Gain} {freq τ ζ α : ℝ}
    {K : Channel (width m) (A × Tag.Bits)} {β : Group3 →* Equiv.Perm A}
    {q : ℕ → ℤ → Letters (A × Tag.Bits)} {l : Filter ℕ} {N : ℕ → ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ} {b : Book κ}
    {P : ℕ → ℝ} {R ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {C₀ C₁ C₂ b₁ L b₂ c H : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "p₀" => Profile.sample (fun i => Survey.panel K ((Y) i) mark) U

open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Recovery.Layer.Band.Tree (combine)
open Survey (extentBox referenceMass)
variable {a : ℝ} {V : ℕ}
local notation "A₀" => A × Tag.Bits
local notation "J" => (j+1:ℕ)
local notation "S₀" => box (extentBox m J)

def root (K : Channel (width m) (A × Tag.Bits)) (G j : ℕ)
    (f : Fin 2 → (A × Tag.Bits) → ℝ) (v : Letters (A × Tag.Bits))
    (w : List Signal.Mark) (i : Index w) :=
  √(referenceMass (K := K) (g := G) (H := thickness 4 j) f w v i)

structure Data (ν : ProbabilityMeasure (SpinConfiguration 2))
    (K : Channel (width m) (A × Tag.Bits)) (G j V : ℕ)
    (f : Fin 2 → (A × Tag.Bits) → ℝ) (v v' : Letters (A × Tag.Bits)) (a : ℝ)
    (Q : Model (Expense.StateSpace (A × Tag.Bits) m (j+1))) : Prop where
  parent : ∀ {w : List Signal.Mark}, Expense.Record K G j w → ∀ i : Index w,
    leg ν ((w.get i).2.1 * width (combine m V)) ≤
      a * root K G j f v w i * leg ν (combine m V)
  child : ∀ {w : List Signal.Mark}, Expense.Record K G (j+1) w → ∀ i : Index w,
    leg ν ((w.get i).2.1 * width V) ≤ a * root K G (j+1) f v' w i * leg ν V
  sign : ∀ {w w' : List Signal.Mark}, Expense.Record K G j w → Expense.Record K G (j+1) w' →
    ∀ (i : Index w) (i' : Index w'), width m*(w.get i).2.1 ≤ (w'.get i').2.1 →
      (w'.get i').2.1 < width m*((w.get i).2.1+1) →
      ∀ {u u' : Direction}, coeff 0 u = (root K G j f v w i)⁻¹ →
        coeff 0 u' = (root K G (j+1) f v' w' i')⁻¹ →
        Assembly.Sign K Q f (w.get i).2.1 u' u

set_option maxHeartbeats 2000000 in
theorem sensors (hν : IsFreeBoundaryState betaChi ν) (hc : Meet.Mixing.Interior K)
    (hf : Magnet.Correct ν ψ e freq τ) (hζ : 0 < ζ)
    (hm : 1 < width m) (hg : 8 ≤ G)
    (hs : Sensors ν ψ e freq τ hc (bits β) q l N)
    (he : ∀ s n S, Profile.base ∘ Profile.test U s n (S := S) = mean (q s n) S) :
    ∃ a ≥ (1:ℝ), ∃ d, ∀ᶠ s in l, ∀ j ∈ Ico d (N s),
      ∀ hb : Baseline U s (-((j+1:ℕ):ℤ)), ∀ x : X, ∃ V ≥ 1, ∃ P : Sensor A₀ 0 V,
        Covariant (bits β) (reader P) ∧
        Measured P ν (table hb (box (extentBox m (j+1))) x) ∧
        Data ν K G j V mark (q s (-(j:ℤ))) (q s (-((j+1:ℕ):ℤ))) a
          (table hb (box (extentBox m (j+1))) x) := by
  obtain ⟨d₁,hd₁,a,ha,hp⟩ := Magnet.source_pair hν Current.bounded_twist hf hm hg hζ 0 K
  obtain ⟨d₂,_,hmix⟩ := Axis.mixed_point hν hc hf hm hg hζ
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hp.and (((tendsto_add_atTop_nat 1).eventually hp).and hmix))
  refine ⟨a,ha,d,?_⟩
  filter_upwards [hs (max d₁ d₂)] with s hs' j hj hb x
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
  obtain ⟨hv,hv',ht⟩ := hd j h₁
  obtain ⟨L,hL,W,W',hw,hw',hw₀⟩ := hs' j h₂
  have hl₁ := (le_max_left ..).trans hL
  have h₀ := Expense.table_measured hb x (he s _ (box (extentBox m (j+1)))) hw₀.draw
  refine ⟨L,hd₁.trans hl₁,W,hw₀.covariant,h₀,?_,?_,?_⟩
  · intro w hr i
    have hi := hv W' (hl₁.trans (Nat.le_add_left ..)) hw'.admissible hr.parcel i
    rw [hw'.draw] at hi
    exact hi
  · intro w hr i
    have hi := hv' W hl₁ hw₀.admissible hr.parcel i
    rw [hw₀.draw] at hi
    exact hi
  intro w w' hr hr' i i' hl hu u u' hy hy'
  exact ht L ((le_max_right ..).trans hL) hw hw' hw₀ hr hr' i i' hl hu h₀ hy hy'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
