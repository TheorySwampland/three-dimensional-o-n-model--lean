module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Stage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Visit

/-! An accepted interval uses the running sensors at their original
levels. Every shorter interval has the corresponding finite visits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run

open Filter Finset MeasureTheory Reference Stress
open Critical Stress.Fixed Stress.Fixed.Construction Meet
open NonGaussian (betaChi)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Selection.Network.Height.Window (readings)
open Selection.Network.Eliminate (low)
open Selection.Letter.Packet.Field Selection.Letter.Packet.Field.Plane.Vertex
open Selection.Letter.Packet.Field.Plane (chamber remote)
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Report (Law)
open Equator.Window.Prediction (gap)
open scoped Classical

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {A I : Type} [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype I] {q₀ r m L N s : ℕ}
    {ψ : RealTest} {f : Piece.Row q₀ r → RealTest} {R : Tag.Vector (Piece.Row q₀ r) → Law A}
    {e : Tag.Gain} {ε d δ τ freq z t κ C η : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {φ : Group3 →* Equiv.Perm A}
    {D : (Tag.Slot (Piece.Row q₀ r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {Q : FieldLaw 2} {p : RealTest} {Δ q : ℝ} [FiniteDimensional ℝ (low Q Δ q)]
    {c r₀ : Spacing}

local notation "K₀" => Lookup.channel ψ f g m z D
local notation "q₁" => Lookup.letters hν S h ψ freq g m z t D L
local notation "P₀" => Lookup.masked hν hS h hψ (Chain.accepted ν g m z t L) freq g m z D L

theorem available (hm : 1 ≤ m) (hs : 2 ≤ s) (hsm : s ≤ m)
    (hmargin : ∀ b i, Mask.coefficient m (Tag.menu ψ f) g b i ≠ 0 → Equator.Window.Prediction.gap 0 i+s ≤ m)
    (u : Lookup.Joint hν hS h hψ freq δ τ g m z t (1/2) D) (hφ : Adapted f R φ) (hinv : Invariant ψ)
    (hk : Compatible (bits φ) K₀) (hd : Lookup.Balanced D)
    (hacc : ∀ᶠ i in axis ν S p Q m L, Chain.accepted ν g m z t L i)
    (hrep : ∀ᶠ i in atTop, Reported ν (q₁ i) (P₀ i) κ ε)
    (b : OrthonormalBasis I ℝ (low Q Δ q)) (F : I → readings (chamber 0 c))
    (Y : I → readings (remote 0 unit)) (hκ : 0 < κ) (hC : 0 < C)
    (hrem : ∀ᶠ j in axis ν S p Q m L,
      let i := width (Chain.radius m L j)
      Removal (Even ν) i (m*i) C η (rawAt hν hS r₀ b F i) (coefAt hν hS r₀ b F Y i)) :
    Available (layout hν hS K₀ (bits φ) q₁ P₀ b F Y r₀ hκ hC ε η) (axis ν S p Q m L) := by
  intro ι l a K hspan
  have hl : axis ν S p Q m L ≤ atTop := inf_le_left
  obtain ⟨j,hj⟩ := eventually_atTop.1 hrep
  have hv := (Table.visits u.rule hm L).filter_mono hl
  filter_upwards [hspan _ hacc,hspan _ hv,hspan _ hrem,
    hspan _ ((eventually_ge_atTop j).filter_mono hl)] with y ha hv hr hj'
  let n := 3*K y+1
  have hi : j ≤ a y := hj' 0 (Nat.zero_le _)
  have hp (i) : Reported ν (q₁ (a y+i)) (P₀ (a y+i)) κ ε := hj _ (hi.trans (Nat.le_add_right _ _))
  have hg := Table.stage_window (a := a y) (n := n) (L := L) hm hs hsm hmargin u hφ hinv hk hd
    (fun i h => ha i (Nat.le_of_lt_succ h)) hp
    (low := fun i => rawAt hν hS r₀ b F (Spin.mesh m L (a y) i))
    (coef := fun i => coefAt hν hS r₀ b F Y (Spin.mesh m L (a y) i))
    (C := C) (η := η) (fun i _ => rawAt_even hν hS r₀ b F _) (fun i h => hr i h.le)
  refine ⟨s,_,hg,?_⟩
  intro i k hi j hj
  refine hv i (by omega) k ?_ j hj
  intro l hl hu
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show a y ≤ l by omega)
  exact ha r (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Run
