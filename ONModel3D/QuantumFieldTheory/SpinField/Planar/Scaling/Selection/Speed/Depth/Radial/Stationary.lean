module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Level

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary

open Asymptotics Filter Residue
open Meet (PositiveScale)
open scoped Topology

variable {X V H Λ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {h : X → H} {Z : X → V} {read : Λ → X} {channel : Λ → Λ}
    {l : Filter ℕ} {u w : ℕ → ℝ} {k : ℕ}
    {raw : ℕ → FormalMultilinearSeries ℝ X V} {f : ℕ → FormalMultilinearSeries ℝ X X}

/-- The comparison uses the same stationary law, kick, cutoff, and
truncated arrays. Only the exponents in the estimates can change. -/
theorem readings (hread : StationaryReadings l h Z u read channel raw f)
    (hu : PositiveScale l u) (hw : PositiveScale l w)
    (hk : 0 < k) (hwu : w =O[l] u) (huw : (fun n => u n ^ k) =O[l] w) :
    StationaryReadings l h Z w read channel raw f := by
  intro z hz he
  obtain ⟨y,p,M,cut,layer,hM,hy,hm,ha,hp⟩ := hread z hz he
  obtain ⟨hs,_,hs',L,hL,hwin,hdep⟩ :=
    scale_bounds hu hw hy hk (lt_of_lt_of_le (by decide : 0 < 2) hM) hwu huw
  refine ⟨y,p,M,cut,layer,hM,hy,?_,estimate hL hwin hdep hs ha,
    prediction hL hwin hdep hs hs' hp⟩
  obtain ⟨h₀,q₀,q₁,h₁,h₂,h₃⟩ := hm
  refine ⟨h₀,q₀,q₁,fun R => ?_,fun R => ?_,h₃⟩
  · exact (h₁ (k*R)).mono fun _ hm => hm.trans (Transfer.power hs' R)
  exact (h₂ (k*R)).mono fun _ hm => hm.trans (Transfer.power hs' R)

variable {ι : Type} [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ X]
    {b : Module.Basis ι ℝ X} {F : ι → MvPowerSeries ι ℂ}

theorem observations
    (ho : Observations l b F u h Z read channel raw f)
    (hu : PositiveScale l u) (hw : PositiveScale l w) (hk : 0 < k)
    (hwu : w =O[l] u) (huw : (fun n => u n ^ k) =O[l] w) :
    Observations l b F w h Z read channel raw f :=
  ⟨ho.bounded,ho.drift,ho.finite,readings ho.positive hu hw hk hwu huw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Stationary
end
