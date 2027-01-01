module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Sources
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! Select the actual masked sensor before the ordinary word. The
present and restarted surveys share the same pair constant and cutoff. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Invariant bits)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier.Spin.Table (masked_turn)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L

variable {κ : Type} {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {G : ℕ} {ζ α : ℝ} {ρ : Group3 →* Equiv.Perm A}
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

set_option maxHeartbeats 1400000 in
theorem sources (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hk : Compatible (bits ρ) K)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ) (hτ : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ s : ℕ, s ≤ 1 →
      Contact.Sources ν K G mark (bits ρ) (fun n i => U (Depth.move i (n+s))) l F b
        (Meet.Weight.threshold w N) (Meet.Weight.actual w N) α C M := by
  have hwidth : 1 < (width m:ℝ) := F.period_gt.trans_eq hm
  have hm' : 1 < width m := by exact_mod_cast hwidth
  have hm₀ : 0 < m := by unfold width at hm'; omega
  obtain ⟨d₀,hd,M,hM,hpair⟩ := Magnet.source_pair hν Current.bounded_twist hf hm' hG hζ 0 K
  obtain ⟨C,hC,hparcel⟩ := Contact.parcels F hm H hτ hα (by omega : 0 < G) hGα 0
  obtain ⟨C',hC',hj⟩ := Contact.enlarge (F := F)
    (hpair.and (eventually_ge_atTop 1)) hC
  refine ⟨C',hC.trans hC',M,hM,fun s hs => ?_⟩
  filter_upwards [supply L u hm₀ hw hN hl hP le_rfl d₀] with n hn y _ j hj'
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj'
  obtain ⟨h₁,h₂⟩ := hj y j hlo
  obtain ⟨_,h₃,h₄,h₅,_⟩ := hn j hhi s (hs.trans h₂)
  let a := Depth.move (-(j:ℤ)) (n+s)
  refine ⟨Chain.radius m L a,hd.trans h₃,Q a,masked_turn hν hS h hψ hρ hi P freq hk L a,h₄,?_⟩
  intro v hv
  rw [← h₄]
  exact h₁ _ h₃ h₅ (hparcel y j ((Layer.later (F.size_nonneg y) hC').trans hlo) v hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
