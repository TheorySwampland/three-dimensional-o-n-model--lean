module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rapidity.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Filter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Rapidity.Sign
import Mathlib.Tactic.Positivity

/-! Represent a fixed pair of words in a signed lattice frame with the same transverse filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Sharp.Rapidity

open Set Filter MeasureTheory
open Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Rotation
open NonGaussian (betaChi)

variable {ν : Grid.Law} {t j : Fin 3} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : Spectrum.Layer ν t H}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] {A B : List Spectrum.Letter} {e d : Bool} {R s : ℝ}

/-- Recover a common table of integer translations in the given time order. -/
structure Panel (L : Spectrum.Layer ν t H) (A B : List Spectrum.Letter) (e : Bool) where
  margin : ℕ
  x : H
  y : H
  read : ∀ v : Site, (margin:ℤ) ≤ v t →
    inner ℂ x (L.step (v - Spectrum.along t (margin:ℤ)) y) = table ν A B (signed e v)

theorem panel (hν : IsFreeBoundaryState betaChi ν) (L : Spectrum.Layer ν t H)
    (A B : List Spectrum.Letter) (e : Bool) : Nonempty (Panel L A B e) := by
  cases e
  · obtain ⟨m,x,y,h⟩ := table_layer hν L A B
    exact ⟨m,x,y,fun v hv => (h v hv).symm⟩
  · obtain ⟨m,x,y,h⟩ := table_layer hν L B A
    exact ⟨m,x,y,fun v hv => (h v hv).symm.trans (table_neg hν A B v).symm⟩

def primary (L : Spectrum.Layer ν t H) (w : Spectrum.HalfWord t) :
    Panel L (left w) w.letters false where
  margin := 0
  x := L.V w
  y := L.V w
  read v hv := by
    have he : Spectrum.along t 0 = 0 := by simp [Spectrum.along]
    rw [Nat.cast_zero,he,sub_zero]
    exact (table_direct L w v (by simpa only [Nat.cast_zero] using hv)).symm

namespace Panel

variable (p : Panel L A B e) (J : Spectrum.Joint L K)

/-- Apply the same gate in the unchanged third direction. -/
def filtered (k : ℝ) : H := J.rep (lift J 2 (gate k)) p.y

theorem filtered_norm (k : ℝ) : ‖p.filtered J k‖ ≤ ‖p.y‖ := by
  have h : ‖J.rep (lift J 2 (gate k))‖ ≤ 1 :=
    (NonUnitalStarAlgHom.norm_apply_le _ _).trans
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun _ => gate_bound _ _)
  exact ((J.rep _).le_of_opNorm_le h p.y).trans_eq (one_mul _)

def budget : ℝ := ‖p.x‖ * ‖p.y‖ * Real.exp p.margin

theorem budget_nonneg : 0 ≤ p.budget := by unfold budget; positivity

def chart (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2) (k : ℝ) (N : ℕ) : Chart :=
  entry (J.modes hR hj h2) (J.repLow R) p.x (p.filtered J k) p.margin N

theorem chart_bound (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2)
    (hs : 1+3*R^(-(1/2:ℝ)) ≤ s) (k : ℝ) (N : ℕ) {z w : ℂ} (h : s*|w.im| ≤ z.re) :
    ‖p.chart J hR hj h2 k N z w‖ ≤ p.budget := by
  refine (entry_bound (J.modes hR hj h2) (J.repLow R) hR hs p.x
    (p.filtered J k) p.margin N h).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (p.filtered_norm J k) (norm_nonneg _)) (Real.exp_pos _).le

def scaled (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2) (k C : ℝ) (N : ℕ) : Chart :=
  fun z w => p.chart J hR hj h2 k N z w / C

theorem scaled_face (hR : 1 ≤ R) (hj : J.Axial j) (h2 : J.Axial 2)
    (hs : 1+3*R^(-(1/2:ℝ)) ≤ s) (k : ℝ) {C : ℝ} (hC : 0 < C)
    (hp : p.budget ≤ C) (N : ℕ) : Face s (p.scaled J hR hj h2 k C N) where
  entire z w hz hw :=
    (entry_entire (J.modes hR hj h2) (J.repLow R) p.x
      (p.filtered J k) p.margin N hz hw).div_const _
  bound z w h := by
    rw [scaled,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC,div_le_iff₀ hC,one_mul]
    exact (p.chart_bound J hR hj h2 hs k N h).trans hp

end Panel

end Sharp.Rapidity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
