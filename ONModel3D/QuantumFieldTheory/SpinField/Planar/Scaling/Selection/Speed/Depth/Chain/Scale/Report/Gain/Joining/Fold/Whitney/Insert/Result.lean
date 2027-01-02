module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Insert.Identify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Sheet

/-! Use one Taylor cutoff for every lag, every point of the original speed ball and every bounded insertion direction. The finite outer templates share this cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

open Critical Filter Reference PowerSeries WordJet Asymptotics
open Meet (PositiveScale BoundedCoeff window depth)
open Meet.Weight (actual Room)
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Meet.Trajectory (layer)
open Actual Potential Network
open Selection.Path (origin)
open Selection.Path.Series (Family)
open Selection.Path.Move (Translates)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Chain.Scale.Report (layers)
open Lag.Recenter (row Follows Span)
open Lag (marks volume)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    {d : Directions p B} {mark : Fin 2 → A → ℝ} {U : ℤ → Reference.Expansion ℕ A X}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × Test.Dual A))} {δ : ℕ → X}
    {N : ℕ → ℕ}

variable {ι : Type} (F : Flow.Frame ι)

theorem Data.comparison (h : Data d mark U R δ J N)
    (hm : 1 < width m) (hF : F.period = (width m:ℝ)) (h₀ : F.ends.unit.val ≤ 1) :
    ∀ M b : ℕ, ∀ᶠ D₀ in atTop, ∀ᶠ n in atTop, ∀ᶠ s in g, ∀ i ≤ depth w b s,
      ∀ x, ‖x‖ ≤ w s → ∀ y, ‖y‖ ≤ 1 → ∀ k,
      let j := depth w D₀ s
      let u := marks F i j k
      |volume F i j * ((∑ r ∈ Finset.range (n+1), coeff r (Lag.inserted d R U mark (s+1) j u x y)) -
        ∑ r ∈ Finset.range (n+1), coeff r (Lag.inserted d R U mark s j u (δ s+x) y))| ≤
          w s^M := by
  intro M b
  let l := g.curry (⊤ : Filter (ℕ × X × X))
  let s := Prod.fst (α := ℕ) (β := ℕ × X × X)
  let i := fun u : ℕ × ℕ × X × X => min u.2.1 (depth w b (s u))
  let x := fun u : ℕ × ℕ × X × X => if ‖u.2.2.1‖ ≤ w (s u) then u.2.2.1 else 0
  let y := fun u : ℕ × ℕ × X × X => if ‖u.2.2.2‖ ≤ 1 then u.2.2.2 else 0
  have ht : Tendsto s l g := by
    intro V hV
    exact eventually_curry_iff.mpr ((show ∀ᶠ u in g, u ∈ V from hV).mono
      fun _ hu => Eventually.of_forall fun _ => hu)
  have hx : ∀ᶠ u in l, ‖x u‖ ≤ w (s u) := by
    filter_upwards [ht.eventually h.speed.pos] with u hu
    unfold x
    split
    · assumption
    · rw [norm_zero]; exact hu.le
  have hy : ∀ᶠ u in l, ‖y u‖ ≤ 1 := by
    filter_upwards with u
    unfold y
    split
    · assumption
    · rw [norm_zero]; exact zero_le_one
  filter_upwards [Lag.Panel.at_depth h.speed b,eventually_ge_atTop 2] with D₀ hD h₂
  let j := depth w D₀ ∘ s
  have hs : Span l g w D₀ s j := ⟨ht,.of_forall fun _ => Nat.le_succ _⟩
  have hi : ∀ᶠ u in l, 4*i u ≤ j u := by
    filter_upwards [ht.eventually hD.2] with u hu
    exact hu _ (min_le_right ..)
  have hh := eventually_all.mpr fun k => h.each F hs hm hF h₀ h₂ rfl hi hx hy k M
  filter_upwards [hh] with n hn
  have hw := eventually_curry_iff.mp (eventually_all.mpr hn)
  filter_upwards [hw] with t hu i₀ hi₀ x₀ hx₀ y₀ hy₀ k
  have he := eventually_top.mp hu (i₀,x₀,y₀) k
  simpa only [i,x,y,j,s,Function.comp_apply,min_eq_left hi₀,ite_eq_left hx₀,
    ite_eq_left hy₀,WordJet.read] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
