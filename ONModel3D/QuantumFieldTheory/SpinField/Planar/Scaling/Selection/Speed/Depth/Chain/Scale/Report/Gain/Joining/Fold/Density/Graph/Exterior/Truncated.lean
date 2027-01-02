module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Frozen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Product

/-! On a fixed multiple of the logarithmic window every retained coefficient is exactly the readout from the measured matrix, evaluated against the delayed column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior

open Filter Finset Network Resolve Meet Selection.Path Selection.Path.Series
open Move Secant
open Shell (jump)
open PowerSeries (coeff)
open scoped Classical Topology

variable {X D E P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace P] {γ η ρ σ : ℝ} {k d : ℕ} {c : ℕ → ℝ}
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}

local notation "Col" => D →L[ℝ] E
local notation "Hist" => Both (D →L[ℝ] E)
local notation "Info" => Table.Map (Line.Index P)

set_option maxHeartbeats 2600000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

variable [Fintype P] [DiscreteMeasurableSpace P]
    {A : Family ℕ X (Table.Map (Line.Index P))} {T : Line.Trace X P}

def traceAt (T : Line.Trace X P) (s m : ℕ) (x : X) (t : ℤ) (j i : ℕ) : Table.Map P :=
  Flow.bounded fun p => coeff i (T s m x t p j)

def finiteRow (η : ℝ) (out : Bool) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ)
    (T : Line.Trace X P) (Y : Family ℕ X (Both (D →L[ℝ] E)))
    (s m n : ℕ) (x : X) (t : ℤ) (J : ℕ) : D →L[ℝ] E :=
  ∑ j ∈ range J, ∑ i ∈ range (n+1), (c j • L (traceAt T s m x t j i)).comp
    ((weight η (t+jump k out d j))⁻¹ • branch (t+jump k out d j)
      (Y s (n-i) (fun _ => x)))

theorem truncated (hρ : 0 < ρ) (hη : η ∈ Set.Ioc (0:ℝ) 1) (hσ : 0 < σ)
    (hγ : γ ∈ Set.Ioo (0:ℝ) (ρ*η)) (out : Bool) (k d : ℕ)
    (L : Table.Map P →L[ℝ] E →L[ℝ] E) (c : ℕ → ℝ) (hA : Line.Reads l w ρ σ A T)
    (Y : Family ℕ X (Both (D →L[ℝ] E))) (B : ℝ) :
    ∀ᶠ s in l, ∀ m n, n ≤ m → ∀ (x : X) (t : ℤ), |(t:ℝ)| ≤ B * window w s →
      branch t (reduce γ (ρ*η)
        (Series.product (∑ j ∈ range ⌈B * window w s⌉₊, row D η σ out k d L c j)
          A Y s n (fun _ => x))) =
        weight γ t • finiteRow η out k d L c T Y s m n x t ⌈B * window w s⌉₊ := by
  filter_upwards [hA B] with s hs m n hn x t ht
  rw [Series.diag,finiteRow]
  simp only [_root_.sum_apply,map_sum,Finset.smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun i hi => ?_
  have hj' : (j:ℝ) ≤ B * window w s :=
    (Nat.lt_ceil.mp (mem_range.mp hj)).le
  have he : sample P t j (A s i (fun _ => x)) =
      Line.fee ρ σ t j • traceAt T s m x t j i := by
    refine Table.ext fun p => ?_
    refine (sample_apply _ _ _ p).trans
      ((hs m i ((mem_range_succ_iff.mp hi).trans hn) x t p j ht hj').trans ?_)
    change _ = Line.fee ρ σ t j * traceAt T s m x t j i p
    erw [traceAt,Flow.bounded_finite]
  exact read_row hρ hη hσ hγ out k d L c _ _ t j _ he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior
end
