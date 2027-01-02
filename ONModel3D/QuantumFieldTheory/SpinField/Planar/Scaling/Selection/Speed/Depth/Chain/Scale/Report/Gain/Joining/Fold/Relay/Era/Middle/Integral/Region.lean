module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Integral.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Reference.Readings

/-! Reserve all positions and signed labels needed to calibrate the axial terms before choosing the length of any insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral

open Critical Network Real
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point)
open Lag.Puncture
open Magnetic.Word.Geometry (Ready)
open Survey (Index)
open scoped Classical Topology

variable {κ : Type} {F : Flow.Frame κ} {b : Book κ} {t : F.Tone}
    {u : Contact.Words t} {j : ℕ} {ε K W B r δ : ℝ} {v : ℤ}

open Meet (PositiveScale window depth)
open Filter

variable {l : Filter ℕ} {w : ℕ → ℝ} {σ : ℝ} {x : Point 2}

local notation "p₀" => Contact.marks b t j u
local notation "a₀" => Subtype.val (Signal.step F j)
local notation "z₀" => Density.Graph.Limb.origin t

theorem reference_region (hτ : ∃ v : ℤ, b.unit.val = F.period^v)
    (hshort : b.unit.val ≤ 1) (hu : Ready ε t j u) (i : Index p₀)
    (hK : 0 ≤ K) (hW : 1 ≤ W) (hB : markPrice F K ≤ B) (hδ : δ ≤ 1)
    (hU : r+9*F.period+3*a₀ ≤ exp (K*W))
    (hL : exp (-K*W)+3*a₀ ≤ Tile.scale b u (Target.numbering b j u i)*δ)
    (hx : x ∈ Tile.side (Tile.scale b u (Target.numbering b j u i)) δ r)
    (hv : |(v:ℝ)| ≤ B*W) (hm : 4*F.period^v ≤ QFTInfra.Foundation.radius x)
    (hn : 4*F.period^v ≤ QFTInfra.Foundation.radius
      (x-Tile.axis (Tile.scale b u (Target.numbering b j u i)))) :
    let y := Middle.Reference.anchor t j (List.get p₀ i).1
    let a := F.octave (Tile.scale b u (Target.numbering b j u i))
    ∀ n : ℕ, (n:ℝ) ≤ B*W → Middle.Reference.Region t y x a v n (B*W) := by
  intro y a n hlen
  obtain ⟨hy,hx'⟩ := radius_price hu i hW hx.1 hU
  have hB₀ := (price_one F hK).trans hB
  have hB₁ := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((show K+1 ≤ markPrice F K from le_max_left ..).trans hB) (zero_le_one.trans hW))
  have h₀ := (mark_range hτ hshort hu i hK hW hδ hL).trans
    (mul_le_mul_of_nonneg_right hB (zero_le_one.trans hW))
  refine ⟨one_le_mul_of_one_le_of_one_le hB₀ hW,h₀,hv,hlen,hy.trans hB₁,hx'.trans hB₁,hm,?_⟩
  have ht : (F.tone a).val = Tile.scale b u (Target.numbering b j u i) :=
    (side_unit hτ hu i).1
  rwa [ht]

theorem chart_range (F : Flow.Frame κ) (hw : PositiveScale l w)
    (hτ : ∃ v : ℤ, b.unit.val = F.period^v) (hshort : b.unit.val ≤ 1)
    (hσ : 0 ≤ σ) (B₀ : ℕ) :
    ∃ A ≥ (1:ℝ), ∀ᶠ D in atTop, ∀ᶠ s in l,
      let W := window w s
      let j := depth w D s
      let δ := exp (-σ*W)
      let R := exp (σ*W)
      ∀ t : F.Tone, F.size t ≤ B₀*W → ∀ u : Contact.Words t, ∀ ε,
        Ready ε t j u → ∀ i : Index (Contact.marks b t j u),
        let r := Tile.scale b u (Target.numbering b j u i)
        let a := F.octave r
        let z := ((Contact.marks b t j u).get i).1
        |(a:ℝ)| ≤ A*W ∧ ∀ B ≥ A, ∀ x ∈ Tile.side r δ R,
          ∀ v : ℤ, |(v:ℝ)| ≤ B*W → 4*F.period^v ≤ QFTInfra.Foundation.radius x →
          4*F.period^v ≤ QFTInfra.Foundation.radius (x-Tile.axis r) →
          ∀ n : ℕ, (n:ℝ) ≤ B*W →
            Middle.Reference.Region t (Middle.Reference.anchor t j z) x a v n (B*W) := by
  obtain ⟨K,hK,h⟩ := Tile.growth F hw hshort hσ B₀
  have hK₀ := zero_le_one.trans hK
  refine ⟨markPrice F K,price_one F hK₀,?_⟩
  filter_upwards [h] with D hd
  filter_upwards [hd,hw.large] with s hs hW
  intro W j δ R t ht u ε hu i r a z
  have hL := hs.2 t ht u ε hu (Target.numbering b j u i)
  have hδ : δ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (zero_le_one.trans hW))
  exact ⟨mark_range hτ hshort hu i hK₀ hW hδ hL,fun _ hB _ hx _ hv hm hn =>
    reference_region hτ hshort hu i hK₀ hW hB hδ hs.1 hL hx hv hm hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle.Integral
end
