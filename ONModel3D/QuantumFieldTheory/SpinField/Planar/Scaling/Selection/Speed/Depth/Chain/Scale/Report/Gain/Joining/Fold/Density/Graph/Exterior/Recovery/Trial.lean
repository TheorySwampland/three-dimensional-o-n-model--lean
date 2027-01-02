module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Uniqueness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Recovery.Tracker

/-! Measure two finite sums with the prescribed time direction. Only the resulting residual and size bound are required on raw observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery

section

open Filter Asymptotics Meet Network Resolve Selection.Path Selection.Path.Series
open Move
open Finset
open Shell (jump)
open scoped Classical Topology

variable (out : Bool)
variable {P X D E : Type} [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k d n : ℕ} {c : ℕ → ℝ}
    {γ η ρ σ C : ℝ} {T : Line.Trace X P} {A : Family ℕ X (Table.Map (Line.Index P))}
    {Y : Family ℕ X (Both (D →L[ℝ] E))}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4800
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 1536

theorem read_partial (hρ : 0 < ρ) (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η)) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) (hA : Aligned l w b m ρ σ A T)
    (Y : Family ℕ X (Both (D →L[ℝ] E))) (n : ℕ) :
    ∀ᶠ s in l, ∀ (x : X) (y : D) (t : ℤ), Inside w b s t →
      branch t (reduce γ (ρ*η) (Series.product
        (∑ j ∈ range (depth w (b s) s), row D η σ out k d L c j)
          A Y s n (fun _ => x))) y =
        weight γ t • full (motion out w b m k d L c T) (reading η Y) n s x y t := by
  filter_upwards [(eventually_all_finset (range (n+1))).mpr
    (fun i _ => hA i)] with s hs x y t ht
  rw [Series.diag,full]
  simp only [_root_.sum_apply,Finset.sum_apply,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [move,motion_in out _ _ _ _ _ ht,Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [read_row hρ hη hσ hγ out k d L c _ _ _ _ _
    (hs i hi x t j ht (mem_range.mp hj))]
  rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem full_out (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (T : Line.Trace X P) (m : ℕ → ℕ) (u : ℕ → Signal X D E) (n s : ℕ)
    (x : X) (y : D) (t : ℤ) (ht : ¬ Inside w b s t) :
    full (motion out w b m k d L c T) u n s x y t = 0 := by
  simp only [full,Finset.sum_apply,move]
  exact Finset.sum_eq_zero fun _ _ => motion_out out k d L c T ht _ _ _ _

end

section

open Filter Meet Network Resolve
open Selection.Path Selection.Path.Series
open scoped Classical Topology

variable (out : Bool)
variable {P Z X D E : Type}
    [MeasurableSpace P] [DiscreteMeasurableSpace P]
    [MeasurableSpace Z] [DiscreteMeasurableSpace Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ℕ} {w : ℕ → ℝ} {b m : ℕ → ℕ} {k n : ℕ} {γ η : ℝ}
    {T : Line.Trace X P} {W : Line.Trace X Z}
    {H : E →L[ℝ] E}
    {L : Table.Map P →L[ℝ] E →L[ℝ] E} {M : Table.Map Z →L[ℝ] E →L[ℝ] E}
    {c d : ℕ → ℝ} {J : Family ℕ X (Both (D →L[ℝ] E))}
    {u : ℕ → Signal X D E}

local notation "Hist" => Both (D →L[ℝ] E)

set_option maxHeartbeats 2000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 1536

abbrev Tests (X D E : Type) := ℕ → Observation X D E

def finite (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (T : Line.Trace X P) (s m n : ℕ) (x : X) (t : ℤ) (J : ℕ) (a : ℕ → ℤ → E) : E :=
  ∑ i ∈ Finset.range (n+1), ∑ j ∈ Finset.range J,
    (c j • L (traceAt T s m x t j i)) (a (n-i) (t+Shell.jump k out d j))

def defect (k : ℕ) (H : E →L[ℝ] E)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (M : Table.Map Z →L[ℝ] E →L[ℝ] E)
    (c d : ℕ → ℝ) (T : Line.Trace X P) (W : Line.Trace X Z)
    (s m n : ℕ) (x : X) (t : ℤ) (J : ℕ) (a : ℕ → ℤ → E) : E :=
  H (a n t) - finite out k 1 L c T s m n x t J a + finite out k 0 M d W s m n x t J a

structure Trial (w : ℕ → ℝ) (η : ℝ) (k : ℕ) (H : E →L[ℝ] E)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (M : Table.Map Z →L[ℝ] E →L[ℝ] E)
    (c d : ℕ → ℝ) (T : Line.Trace X P) (W : Line.Trace X Z)
    (J : Family ℕ X (Both (D →L[ℝ] E))) (s B N R : ℕ) (a : Tests X D E) : Prop where
  small : ∀ i ≤ N, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ∀ t,
    ‖a i x y t‖ ≤ (w s)⁻¹
  bound : ∀ i ≤ N, ∀ m ≥ N, ∀ x : X, ‖x‖ ≤ 1 → ∀ y : D, ‖y‖ ≤ 1 → ∀ t : ℤ,
    |(t:ℝ)| ≤ (B:ℝ)*window w s →
      ‖weight η t • defect out k H L M c d T W s m i x t (depth w B s) (fun n => a n x y) -
        branch t (J s i (fun _ => x)) y‖ ≤ w s ^ R

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup D] [NormedSpace ℝ D] in
theorem full_in {s : ℕ} {t : ℤ} (hi : Inside w b s t)
    (k d : ℕ) (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (T : Line.Trace X P) (m : ℕ → ℕ) (u : ℕ → Signal X D E) (n : ℕ)
    (x : X) (y : D) :
    full (motion out w b m k d L c T) u n s x y t =
      finite out k d L c T s (m s) n x t (depth w (b s) s) (fun i => u i s x y) := by
  simp only [full,Finset.sum_apply,move,finite]
  exact Finset.sum_congr rfl fun _ _ => motion_in out k d L c T hi m _ _ _

def tests (u : ℕ → Signal X D E) (s : ℕ) : Tests X D E :=
  fun n => u n s

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Recovery
end
