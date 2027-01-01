module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Finer
import Mathlib.Tactic.Linarith

/-! Use a chart whose active support is exactly the prescribed cube. At every descendant the reader is the original stationary sensor in its rescaled frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain

open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution origin embed)
open Recovery.Letter (Word)
open Translation.Placement (Beyond Outer Decoder Index install)
open Reading (groupedReader)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

variable {n N : ℕ} {R : Resolution} {i : Fin (R.count n)}

def unitAxis (_ : ℕ) : Spacing := ⟨1,one_pos⟩

theorem no_beyond (R : Resolution) (n N : ℕ) (i : Fin (R.count n)) :
    ¬ Beyond R n N i (unitAxis n) origin := by
  intro h
  have he := h.trans (dist_le_norm_add_norm _ _)
  rw [R.center_unit,Spherical.Atlas.embed_norm] at he
  change R.room n + 2*((N:ℝ)+1)/1 ≤ 1+1 at he
  linarith only [he,R.room_pos n,Nat.cast_nonneg (α := ℝ) N]

theorem unit_zone (R : Resolution) (n N : ℕ) : zone R n N (unitAxis n) = box N := by
  refine Finset.Subset.antisymm ?_ (central ..)
  intro x hx
  by_contra ho
  exact no_beyond R n N _ (decode hx ho).2

variable {A : Type} [Fintype A] {W : Reader A} {Q : FieldLaw 2} {m : ℕ} {Δ : ℝ}
    {a : Decoder Index A} {S : ℕ → ℕ}

def rectangle (Q : FieldLaw 2) (W : Reader A) (Δ : ℝ) (m : ℕ)
    (a : Decoder Index A) (R : Resolution) (S : ℕ → ℕ) :
    Region Q W Δ m a R S unitAxis where
  outer n _ hz ho := False.elim (ho (unit_zone R n (S n) ▸ hz))
  placed n := ⟨fun _ hz ho => False.elim (ho (unit_zone R n (S n) ▸ hz)),
    fun _ hz ho => False.elim (ho (unit_zone R n (S n) ▸ hz)),injective ..⟩
  decode n _ hz ho := False.elim (ho (unit_zone R n (S n) ▸ hz))

variable {B : Type} [Fintype B] {Y : Reader B} {μ : FieldLaw 2} {Z : Finset Site}

theorem install_box (h : Z ⊆ box N) (o : Outer μ Y n N Z) :
    install o = Y.sensor := by
  have he : (install o).read = Y.sensor.read :=
    funext fun ω => funext fun z => dite_eq_right fun hz => hz.2 (h hz.1)
  generalize install o = P at he ⊢
  generalize Y.sensor = V at he ⊢
  cases P
  cases V
  congr


theorem rectangle_read (n : ℕ) :
    (rectangle Q W Δ m a R S).read n = (groupedReader W Δ m).sensor :=
  install_box (unit_zone R n (S n)).le _

open Translation.Placement (finer tests)
open Recovery.Smooth.Exterior.Ball (values)
open Selection.Letter.Packet.Sensor (D)

theorem finer_box (h : Z ⊆ box N) (o : Outer μ Y n N Z)
    (ha : ∀ ω, a.law (values tests ω) = W.law ω) (j : ℕ) (ω : Field 2) (y : Site) :
    (finer Δ m j o a).read ω y = W.sensor.read ((D Δ m)^[j] ω) y := by
  refine (dite_eq_right (fun hz => hz.2 (h hz.1))).trans ?_
  exact ha (((D Δ m)^[j] ω).comp (Reference.translate y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain
end
