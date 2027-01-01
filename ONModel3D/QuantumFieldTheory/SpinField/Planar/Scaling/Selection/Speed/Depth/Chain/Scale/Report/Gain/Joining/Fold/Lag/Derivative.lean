module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Stage
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Leibniz

/-! Differentiate the scalar graph at its measured center. The degree n
diagonal comes from degree n+1 of the very same physical graph, so the
zeroth-order replacement of the table never enters this derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Move Secant
open Meet.Weight (Room start_mono)

variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem differentiate (p : FormalMultilinearSeries ℝ X E) (n : ℕ) (x : X) :
    HasFDerivAt (fun z => p (n+1) (fun _ => z)) (p.derivSeries n (fun _ => x)) x :=
  Move.term_derivative p x (n+1)

theorem differentiate_read (L : E →L[ℝ] V) (p : Family ℕ X E)
    (s n : ℕ) (x : X) :
    derivative (Move.read L p) s n (fun _ => x) = L.comp (derivative p s n (fun _ => x)) :=
  (differentiate (Move.read L p s) n x).unique
    (L.hasFDerivAt.comp x (differentiate (p s) n x))

variable {κ : Type*} [FiniteDimensional ℝ X] {F : Flow.Frame κ} {l : Filter ℕ} {w A : ℕ → ℝ}
    {r : ℕ → F.Tone → ℝ} {H C u v : ℝ} {N : ℕ → ℕ} {a : Arm.Rate}
    {graph : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {p : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {z : ℕ → Table.Map F.Tone}

theorem raw_derivative (h : Arm.Stage l F A N graph r a C H)
    (hm : Layer.Matches l (Layer.chart F) A N (Layer.weigh F u (Arm.layers graph)) p C)
    (hr : Room l w A N) (hu : u ≤ v) (z : ℕ → Table.Map F.Tone) (n : ℕ) :
    ∀ᶠ s in l, ∀ t, F.size t ≤ A s → ∀ x y : X,
      Layer.load F v t *
        derivative (Move.read (F.widen u v) (Magnetic.raw (Layer.chart F) z A N p))
          s n (fun _ => x) y t =
        fderiv ℝ (fun q => PowerSeries.coeff (n+1) (graph s (N s) t q)) x y := by
  filter_upwards [hm.current hr z (n+1) (Nat.succ_ne_zero _),h.graded,hr.depths C h.initial]
    with s hs hg hn t ht x y
  have hd := hg t ht _ (mem_Icc.mpr ⟨(start_mono h.initial ht).trans hn,le_rfl⟩)
  let L : Table.Map F.Tone →L[ℝ] ℝ := Layer.load F v t • Table.eval t
  let R := Move.read (F.widen u v) (Magnetic.raw (Layer.chart F) z A N p)
  have he : L ∘ (fun q => R s (n+1) (fun _ => q)) =
      fun q => PowerSeries.coeff (n+1) (graph s (N s) t q) := by
    funext q
    change Layer.load F v t *
      F.widen u v (Magnetic.raw (Layer.chart F) z A N p s (n+1) (fun _ => q)) t = _
    refine (congrArg (fun z : ℝ => Layer.load F v t * z)
      (Table.relax_apply_of_le F.size F.size_nonneg F.measurable_tone hu
        (Magnetic.raw (Layer.chart F) z A N p s (n+1) (fun _ => q)) t)).trans ?_
    refine (congrArg (fun z : ℝ => Layer.load F v t * (Real.exp (-(v-u) * F.size t) * z))
      (hs (fun _ => q) t)).trans ?_
    rw [ite_eq_left ht,← mul_assoc]
    have hl : Layer.load F v t * Real.exp (-(v-u) * F.size t) = Layer.load F u t :=
      F.load_tone u v t
    rw [hl,Arm.layers,hd.diagonal,mul_inv_cancel_left₀ (Layer.load_pos F u t).ne']
  rw [← he,(L.hasFDerivAt.comp x (differentiate (R s) n x)).fderiv]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag
end
