module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Cover
import Mathlib.Tactic.Positivity

/-! For all retained points and all occupied cells, the physical and lattice distances share the same logarithmic window bounds. Each signed reference remains paired with its original occurrence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open Critical Network MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (scene Ready)
open Contact (Words)
open Survey (Index)
open Real (exp)
open scoped Topology Classical symmDiff

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone} {u : Words t}
    {j : ℕ} {a v R r δ ε σ : ℝ} {x y z : Point 2} {i c : Site}

open Meet (PositiveScale depth window)

variable {l : Filter ℕ} {w : ℕ → ℝ}

set_option maxHeartbeats 1800000 in
theorem margin (F : Flow.Frame κ) (hw : PositiveScale l w) (hτ : b.unit.val ≤ 1)
    (hσ : 0 ≤ σ) (B : ℕ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ D in atTop, ∀ᶠ s in l,
      let W := window w s
      let j := depth w D s
      let a := (Signal.step F j).val
      let δ := exp (-σ*W)
      let R := exp (σ*W)
      let L := exp (-K*W)
      let U := exp (K*W)
      ∀ t : F.Tone, F.size t ≤ B*W → ∀ u : Words t, ∀ ε, Ready ε t j u →
        let p := Contact.marks b t j u
        (∀ x ∈ main b u δ R ∪ tiles a (origin t) (Belt.main p δ (F.period^j*R)),
          let c := address a (origin t) x
          ‖x-origin t‖ ≤ U ∧ a*‖c‖ ≤ U ∧
            ∀ i : Index p, Bounds a L U x (center u (Target.numbering b j u i)) c (p.get i).1) ∧
        ∀ i : Index p, ∀ x ∈ side (scale b u (Target.numbering b j u i)) δ R ∪
            tiles a 0 (Belt.side (p.get i).2.1 δ (F.period^j*R)),
          let c := address a 0 x
          ‖x‖ ≤ U ∧ a*‖c‖ ≤ U ∧ Bounds a L U x 0 c 0 ∧
            Bounds a L U x (axis (scale b u (Target.numbering b j u i))) c
              (Survey.axis (p.get i).2.1) := by
  obtain ⟨K,hK,h⟩ := growth F hw hτ hσ B
  refine ⟨K,hK,?_⟩
  filter_upwards [h] with D hd
  filter_upwards [hd,hw.large] with s hs hw₀
  intro W j a δ R L U t ht u ε hu p
  obtain ⟨hU,hL⟩ := hs
  have hδ : δ ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (zero_le_one.trans hw₀))⟩
  have hR : 0 ≤ R := (Real.exp_pos _).le
  exact ⟨fun _ hx => main_bounds hu hδ hR (hL t ht u ε hu) hU hx,
    fun i _ hx => side_bounds hτ hu i hδ hR (hL t ht u ε hu _) hU hx⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
