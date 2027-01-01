module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Affine
import Mathlib.Tactic.Linarith

/-! Produce the required physical endpoint bounds on every sufficiently deep visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


theorem Budget.pressure (h : Budget r k γ) (z : Sample) (hz : s.Valid z)
    (hm : 2 ≤ s.depth z.L z.R z.j) :
    ∀ t ∈ Icc (z.j:ℝ) (z.j + 2*(γ*s.depth z.L z.R z.j)+1), series ν S p t ∈ s.O := by
  intro t ht
  have hu : 0 ≤ s.depth z.L z.R z.j := zero_le_two.trans hm
  have hl : s.depth z.L z.R z.j ≤ z.j-z.L := (min_le_right ..).trans (min_le_left ..)
  have hr : s.depth z.L z.R z.j ≤ z.R-z.j := (min_le_right ..).trans (min_le_right ..)
  exact hz.2.2 t ⟨by linarith only [hu,hl,ht.1],by
    linarith only [mul_le_mul_of_nonneg_right h.speed hu,hm,hr,ht.2]⟩

theorem Budget.covered (h : Budget r k γ) (hw : Well s) (ha : Spot.Tracking hν C k N)
    (hC : 1 ≤ C) :
    ∃ D ≥ (1:ℝ), C+C ≤ D ∧
      s.Covered γ D (fun L R j => value s r L R j 0) := by
  obtain ⟨K,hK,N₀,hp₀⟩ := hw.ready
  obtain ⟨D,hD,N₁,x₀,hx₀,hd⟩ := Grid.affine hν hS hK
  obtain ⟨U,hU,N₂,hu⟩ := Grid.bounded hν
  let P := C+C+3*D+3*U
  have hc : 1 ≤ P := by unfold P; linarith only [hC,hD,hU]
  refine ⟨P,hc,by unfold P; linarith only [hD,hU],?_⟩
  refine (late s h.positive (max N (max N₀ (max N₁ N₂))) (max 3 x₀)).mono ?_
  rintro z hz ⟨hx,hn,hm⟩
  obtain ⟨hN,h'⟩ := max_le_iff.mp hn
  obtain ⟨hN₀,h''⟩ := max_le_iff.mp h'
  obtain ⟨hN₁,hN₂⟩ := max_le_iff.mp h''
  let x := γ*s.depth z.L z.R z.j
  have hl : 3 ≤ x := (le_max_left ..).trans hx
  have hx₂ : 2 ≤ x := by linarith only [hl]
  have he : x ≤ 2*x := by linarith only [hl]
  have hr := hp₀ z.j (Nat.cast_nonneg _) hN₀ (2*x) (hx₂.trans he) (h.pressure z hz hm)
  have hs := hr.2 0 ⟨le_rfl,log_nonneg one_le_two⟩
  rw [add_zero] at hs
  have hc₀ : 0 ≤ C := zero_le_one.trans hC
  have ha₀ := h.at_zero (s := s) (j := z.j) (R := z.R) ha hz.2.1 hx₂ he hN
  have hs₀ := (h.setup (s := s) (j := z.j) (R := z.R) hz.2.1 hx₂ he
    (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).1
  refine ⟨show 4 ≤ exp x by linarith only [add_one_le_exp x,hl],?_,
    continuous_H hν hs₀.smooth hs₀.window _ _ _⟩
  exact control (measurable_H hν hs₀.smooth hs₀.window _ _) hx₂ (codim_mem hs)
    hc₀ hD.le hU.le (show C+3*D+3*U ≤ P by unfold P; linarith only [hc₀])
    ha₀ (hu _ hN₂ (exp_pos _)) (hd ((le_max_right ..).trans (hx.trans he)) hN₁ hr
      (exp_pos _) (radius k (zero_le_two.trans hx₂)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
