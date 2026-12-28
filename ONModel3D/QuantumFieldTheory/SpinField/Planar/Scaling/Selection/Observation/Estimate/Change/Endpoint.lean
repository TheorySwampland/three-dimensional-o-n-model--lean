module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Local

/-! # The displacement error of one endpoint on an interior mirror -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change

open Critical NonGaussian MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Mesh (Local)
open Stress.Fixed.Construction.Mesh.Grid (Law Input Controlled)
open Displacement
open QFTInfra.LatticeMaximalCorrelation renaming shift → move
open Stress.Fixed.Construction.Mesh
open Displacement renaming central → derivative
open QFTInfra.LatticeMaximalCorrelation (shift_smul shift_sub shift_add shift_zero)
open Stress.Fixed.Construction.Mesh renaming sample → measured
open Shell (mirror)

/-- One unscaled scalar on the common support, with the cost of the
centered difference of its average on any enclosing wall. -/
structure Endpoint (ν : Law) (X : Observable) (w l : ℕ) (m t B : ℝ) : Prop where
  support : InBox ν w X
  start : prediction X w ≤ 2 * B
  short : l ≤ w
  width : (l:ℝ) ≤ 256 * m * t^8
  bounded : IsBoundedObservable (Displacement.average (box l) id X)
  mean : ∀ k, 2*w < k → prediction (Displacement.average (box l) id X) k ≤ 2 * B
  gradient : ∀ k, 2*w < k →
    prediction (derivative 0 (Displacement.average (box l) id X)) k ≤
      24 * B / (m * t^8)

/-- Uniform comparison of the half-space mirror and a smaller free wall. -/
def Wall (ν : Law) (J : ℝ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ X : Observable, Measurable X → MemLp X 2 ν.toMeasure →
    DependsOn X (box r : Set Site) → ∀ s : ℕ, 8*r < s → mirror ν X s ≤ J * prediction X r

variable {ν : Law} {X : Observable} {r l w s : ℕ} {m t B J : ℝ}

/-- The separation between the averaging radius and the support
leaves at least four powers of the fine mesh fraction. -/
theorem Endpoint.error (h : Endpoint ν X w l m t B)
    (hν : IsFreeBoundaryState betaChi ν) (hJ : 0 < J) (hb : Wall ν J)
    (hm : 0 < m) (ht : 0 < t) (ht' : t ≤ 1)
    (hw : m*t ≤ w) (hs : 20*w ≤ s) :
    mirror ν (X - Displacement.average (box l) id X) s ≤
      1536 * Displacement.rate * J * B * t^4 := by
  have hw₀ : 0 < w := Nat.cast_pos.mp ((mul_pos hm ht).trans_le hw)
  have hs₀ : 0 < s := by omega
  have hs' : m * t ≤ s := hw.trans (Nat.cast_le.mpr (by omega))
  have hr := h.short
  have ha := average_error hν h.support (by omega : 8*w ≤ s) (by omega : 8*l ≤ s)
    hs₀ (S := box l) (f := id) ⟨0,mem_box_norm.mpr (by simp)⟩ (fun _ hv => hv)
  have hf := (hb w hw₀ X h.support.measurable h.support.memLp h.support.dependsOn (s/2)
    (by omega)).trans (mul_le_mul_of_nonneg_left h.start hJ.le)
  have hratio : (l:ℝ) / s ≤ 256 * t^4 := by
    rw [div_le_iff₀ (by positivity)]
    refine h.width.trans ?_
    calc
      _ = 256 * t^7 * (m*t) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one ht.le ht' (by decide : 4 ≤ 7)) (by norm_num)) hs'
          (by positivity) (by positivity)
  have hp := Displacement.rate_pos
  rw [mul_div_assoc] at ha
  exact (ha.trans (mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity))
    hf (Shell.mirror_nonneg ..) (by positivity))).trans_eq (by ring)

theorem Endpoint.inBox (h : Endpoint ν X w l m t B) (hν : IsFreeBoundaryState betaChi ν) :
    InBox ν (2*w) (Displacement.average (box l) id X) :=
  (average_support hν h.support (l := l) (S := box l) (f := id)
    (fun _ ha => ha)).enlarge (by have := h.short; omega)

variable {U : Network} {g : ℕ → ℝ} {A D E : ℝ} {n : ℕ}

theorem of_sample (hu : Local ν (measured U g A n) r D)
    (hv : Translates ν (measured U g A n) r E)
    (hm : 0 < m) (ht : 0 < t) (hD : D ≤ B) (hE : E ≤ B)
    (hr : r ≤ w) (hw : 0 < w) (hl : l ≤ w)
    (hl' : (l:ℝ) ≤ 256 * m * t^8) (hl₀ : m * t^8 ≤ 2 * (2 * (l:ℝ) + 1)) (p : Part) :
    Endpoint ν (probe U g A p n) w l m t B := by
  have hs : probe U g A p n = scalar p (measured U g A n) := rfl
  refine ⟨InBox.enlarge ⟨hu.probe_measurable p,hu.probe_memLp p,hu.probe_support p⟩ hr,
    (hu.probe_prediction p hr hw).trans (mul_le_mul_of_nonneg_left hD zero_le_two),
    hl,hl',?_,?_,?_⟩
  · rw [hs, ← scalar_smooth]
    exact scalar_bounded (fun i j => (hv.average l i j).bounded) p
  · intro k hk
    rw [hs, ← scalar_smooth]
    have hx := hv.smooth_local hu l
    have hy := Local.probe_prediction (U := fun _ _ => smooth l (measured U g A n))
      (h := g) (A := A) (n := n) hx p (by omega : r+l ≤ k) (by omega)
    exact hy.trans (mul_le_mul_of_nonneg_left hE zero_le_two)
  intro k hk
  rw [hs, ← scalar_smooth]
  refine (hv.scalar_price (by omega) p 0).trans ?_
  have hn := (hv.original 0 0).nonneg.trans hE
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 12)) hl₀
    (by positivity) (by positivity)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Discrete.Change
end
