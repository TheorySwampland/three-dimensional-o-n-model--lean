module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Price

/-! Use one cut for every lower degree. Its true top radius includes the signed displacement and its entrance radius stays in the polynomial band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle

open Critical Filter Network
open Lag.Axis (scale)
open Network.Flow.Mark (Book)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp log)
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {J C j d N B m k i n : ℕ} {v : ℤ}


structure Segment (F : Flow.Frame κ) (d j J m : ℕ) (v : ℤ) where
  n : ℕ
  cut : Lag.Band.Cut F d J (delay J j v) n
  keep : m ≤ n
  exact : (scale F (delay J j v) J).val = F.period^v * F.period^j

variable [Fintype κ] {ρ χ G L W σ E : ℝ}

theorem segments (F : Flow.Frame κ) (d : ℕ) (hC : 2 ≤ C) :
    ∀ᶠ j : ℕ in atTop, ∀ {ρ χ G L W σ E : ℝ} {k m : ℕ} {v : ℤ},
      Priced F ρ χ G L W σ E j (C*j) k m → (v.natAbs:ℝ) ≤ L*W →
      Nonempty (Segment F d j (C*j) m v) := by
  filter_upwards [space F d hC] with j hs
  intro ρ χ G L W σ E k m v hp hv
  have h₁ : 2*v.natAbs ≤ j := by have := hp.delayed hv; omega
  obtain ⟨n,hn,hl⟩ := hs v h₁
  exact ⟨⟨n,hn,Nat.cast_le.mp (hp.length.trans hl),high F hC h₁⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Era.Middle
end
