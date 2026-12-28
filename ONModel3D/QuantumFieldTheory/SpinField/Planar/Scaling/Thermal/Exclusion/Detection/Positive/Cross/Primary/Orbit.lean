module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary.Dense

/-! All continuous ground time shifts follow from the original
disk wave at time one and its own exterior estimate. In particular
the third scale needs no lattice measurement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary

open Filter
open Selection.Threshold (Fiber)
open Mixing (RegularHeat SimpleBottom)
open Delete.Exterior (Motion System PointField)
open Cross.Ratio (step frame Meet)
open Signed (Realization)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N : ι → ℕ} {P : Fiber} [CompleteSpace P.E]
  {A : Frame P l} {G : Motion P} {s t b : ℝ} {J : ℕ} {χ ψ : P.Charge}
  {R : Requirement P l N}
  (Y : Realization (frame A G) χ ψ R)
  (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
  (hu : terminal χ (G.terminal 1) = P.ground χ)
  (hc : G.Charge χ ψ) (hp : ∀ y, G.H (P.project χ y) = P.project χ (G.H y))
  (hs : SimpleBottom P χ)

include Y h hn hh hu hc hp hs

theorem all (ht : 0 < t) : Meet G (P.bottom χ) (P.ground χ) 1 t :=
  extend h hn hh (P.ground_ne χ) (fun _ => scalar Y h hn hh hu hc hp hs)
    (Ratio.two h hn hh (Ratio.direct h hn hu)) ht

theorem third : G.H (G.H (P.ground χ)) = (3:ℝ)^(-P.bottom χ) • G.L 3 (P.ground χ) := by
  have he := (meet h hn hh (by norm_num : (1:ℝ)<3)).mp
    (all Y h hn hh hu hc hp hs (by norm_num))
  have h₃ := congrArg (G.L 3) he
  rwa [back G (by norm_num),show (3:ℝ)-1 = 1+1 by norm_num,
    Ratio.add h hn hh one_pos one_pos,Ratio.one,Ratio.one,map_smul] at h₃

theorem field :
    PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) Y.K :=
  Ratio.field h hn hh hu (third Y h hn hh hu hc hp hs) Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Primary
end
