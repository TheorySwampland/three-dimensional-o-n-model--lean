module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Smooth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Null
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Link.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Limit
import Mathlib.Tactic.Linarith

/-! Read the moving exterior directly on the compensated sheet. The marked input carries all powers of the price and the exterior is ordinary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap unitTest)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet RealJet)
open Module MvPowerSeries Finset Filter
open LocalTest (regular blend)
open Selection.Return.Local
open scoped Classical Topology


open Network Network.Flow
open Module
open Network.Flow.Mark (Book Space Trace view)
open Letter.Period.Magnetic.Short.Free (Fields)
open Letter.Period.Magnetic.Short (Cloud locations)
open Slot (Mass Room)
open UniqueCFT.Rigidity.Arc (realForm)
open Recovery.Local.Link (Sheet)
open Full (testAt normal_test)
open QFTInfra.Foundation (Point)

variable {A κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α) {F : Network.Flow.Frame κ} {q γ : ℝ} {η : Wide}
    {n M : ℕ} {hn : n ≤ M} {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {o : F.Tables} {y : (Fin r → ℝ) → Table.Map F.Tone}
    {h : Room F q η γ} (S : Sheet hn ψ h o y)
    (he : S.form = W.read M ((realForm n).val.comp ψ))
    {k j l : ℕ} {x : Cloud k} (c : Fin k → Fin 2) {Y : ℕ → Cloud k}
local notation "J" => Jet ℂ n
local notation "E" => Mass F q

theorem satellite_action (hx : Spread F x j) (w : Slot.Local F q) :
    testAt (S.probes (exteriorWord x c (orbitUnit F j))) (Slot.point η w) =
      Network.Flow.Mark.view S.form (exteriorWord x c (orbitUnit F j)) (S.active w) := by
  let O := exteriorWord x c (orbitUnit F j)
  let ho := hx.remote h S.placement c
  have hp : Plain O := exteriorWord_plain x c _
  let Z : S.Outside := ⟨O,ho,Network.Flow.Mark.view S.form O,S.book.socket_plain S.form S.dual h.fit ho hp⟩
  have hu := S.socket_value Z w
  have hc : count Z.word.2 = 0 := sum_eq_zero fun i _ => hp i
  rw [Sheet.reading,hc,pow_zero,map_one] at hu
  rw [LinearMap.smul_apply,one_smul] at hu
  exact hu

theorem active_inside (w : Slot.Local F q) : S.active w ∈ localSpan J :=
  Submodule.smul_of_tower_mem _ _
    (inner_state h S.book S.form S.dual w)

include he

theorem moving_atom (hx : Spread F x j) (hy : ∀ i, Spread F (Y i) j)
    (ht : Tendsto Y atTop (𝓝 x)) (w : Slot.Local F q) (L : Dual ℝ J) :
    Tendsto (fun i => L (testAt (S.probes (exteriorWord (Y i) c (orbitUnit F j)))
      (Slot.point η w))) atTop
      (𝓝 (L (testAt (S.probes (exteriorWord x c (orbitUnit F j))) (Slot.point η w)))) := by
  simp only [satellite_action S c hx w,fun i => satellite_action S c (hy i) w,he]
  exact inner_limit W ((realForm n).val.comp ψ) c _ hx hy ht (active_inside S w) L

theorem moving_read (hx : Plan F q x j l) (hy : ∀ i, Plan F q (Y i) j l)
    (ht : Tendsto Y atTop (𝓝 x)) (v : Values n E) (L : Dual ℝ J) :
    Tendsto (fun i => L (pair (S.probes (exteriorWord (Y i) c (orbitUnit F j))) v))
      atTop (𝓝 (L (pair (S.probes (exteriorWord x c (orbitUnit F j))) v))) := by
  have g := Full.chart hn ψ h.fit.one h.upper η o S.analytic
  refine bounded_tests (η := η) (fun i => normal_test (g.normal _)) (normal_test (g.normal _))
    (fun T => ?_) (moving_atom W S he c hx.spread (fun i => (hy i).spread) ht) v L
  obtain ⟨C,hC,hB⟩ := uniform g S.invariant hx h S.placement c T
  exact ⟨C,hC,fun i => hB _ (hy i)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
