module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Balance.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rim.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Diagonal.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Rate.Result
import Mathlib.Tactic.Linarith

/-! A common late estimate for the chart correction
and the mixed response. The witnesses for the two curvature
bands are taken on the same trajectory. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Source.Motion Source.Insertion
open Source.Lattice (Window)
open QFTInfra.Foundation (Point)
open scoped Topology

namespace Balance

variable {F : Frame} {w : Window} {u t s : ℝ} {W ω b : Point 2 → ℝ}

open Peak.Exchange (dilation Joint)
open Elapsed (mask difference)
variable {n x C D J K H : ℝ} {a : ℝ → ℝ → ℝ}

open Peak (Sample)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {o : Scene hν hS hp} {r : Rates} {γ δ C₀ : ℝ} {z : Sample}

set_option maxHeartbeats 1400000 in
theorem exchange (hd : δ ≤ 1) (hr : o.Room r δ C₀) (hγ : 0 < γ)
    (hl : γ ≤ r.b_x) (h : Linked o r γ)
    (hrm : ∃ C ≥ (1:ℝ), o.Late (Rim.Reading o r γ C))
    (hdg : ∃ D ≥ (1:ℝ), o.Late (Diagonal.Error o r γ D))
    (hrt : ∃ J ≥ (1:ℝ), o.Late (Rate.Response o r γ J)) :
    o.ExchangeLaw r γ := by
  obtain ⟨hf,⟨U,hu⟩,⟨K,hK,h₄⟩,H,hH,h₅⟩ := h
  obtain ⟨C,hC,h₁⟩ := hrm
  obtain ⟨D,hD,h₂⟩ := hdg
  obtain ⟨J,hJ,h₃⟩ := hrt
  let V := bill o C D J K H
  have hv : (C+(D+J))+K ≤ V := le_max_right ..
  have hp : 0 ≤ V := by linarith only [hC,hD,hJ,hK,hv]
  apply Scene.exchange hd hr hγ hf hu (D := V)
  have hf' := Scene.Late.advance hu
  refine ((Scene.Late.depth o o.threshold).and ((Scene.Late.deep o 2).and (hu.and (hf'.and
    (h₁.and (h₂.and (h₃.and (h₄.and h₅)))))))).mono ?_
  rintro z hz ⟨hn,hm,h₀,hk,h₁,h₂,h₃,h₄,h₅⟩
  have hh : γ*o.depth z.L z.R z.j ≤ 2*(γ*o.depth z.L z.R (z.j+1)) :=
    (div_le_iff₀' two_pos).mp (Peak.Exchange.next_window o.initial.A.power hγ hm)
  have he := Fixed.regular_pressure hz hn hH h₅
    (show H*(o.R.K+2) ≤ V from le_max_left ..) h₀.deep
  refine ⟨Fixed.pressure _ _,Scalar.slope _ _,h₀.deep,hp,h₀.reduce.2,
    hk.continuous.mono (Peak.Exchange.band_mono hh),he.scalar,he.slope,he.smooth,he.control,?_⟩
  exact fun s hs => (error hz hn hd hr h₁ h₂ h₃ h₄ hl hs).trans
    (mul_le_mul_of_nonneg_right hv (exp_pos _).le)

theorem uniform (hl : o.Uniform (Linked o)) (hr : Rim.General o)
    (hd : Diagonal.General o) (ht : Rate.General o) :
    o.Uniform o.ExchangeLaw := by
  obtain ⟨δ,hδ,C₀,hC,h⟩ := Scene.uniform_and hl
    (Scene.uniform_and hr (Scene.uniform_and hd ht))
  refine ⟨δ,hδ,C₀,hC,fun r h₀ => ?_⟩
  filter_upwards [h r h₀,Ioc_mem_nhdsGT h₀.annulus.1] with γ h₁ hγ
  exact exchange hδ.2 h₀ hγ.1 hγ.2 h₁.1 h₁.2.1 h₁.2.2.1 h₁.2.2.2

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
