module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Follow

/-! Finite comparison at a fixed lag uses only the reference pairs that occur in this particular word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin

open Reference Filter Finset
open Chain.Scale.Report.Gain.Carrier.Contact (Words)
open Meet.Mixing (mean)
open Survey (Index)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {Z : ℕ → Letters A} {q : Letters A}
    (mark : Fin 2 → A → ℝ) (j : ℕ) (z : List Signal.Mark)

def Positive (q : Letters A) : Prop :=
  ∀ i : Index z, 0 < mean q (Lag.pairSites (z.get i).2.1) (Lag.pairTest mark (z.get i).2.1)

theorem test {T : Finset Site} (h : Words l Z q) {f : ℕ → (↥T → A) → ℝ} {g : (↥T → A) → ℝ}
    (hf : ∀ x, Tendsto (fun s => f s x) l (𝓝 (g x))) :
    Tendsto (fun s => mean (Z s) T (f s)) l (𝓝 (mean q T g)) :=
  tendsto_finsetSum _ fun x _ => (h T x).mul (hf x)

theorem value (h : Words l Z q) (hp : Positive mark z q)
    {f : ℕ → (↥(box (j^2)) → A) → ℝ} {g : (↥(box (j^2)) → A) → ℝ}
    (hf : ∀ x, Tendsto (fun s => f s x) l (𝓝 (g x))) :
    Tendsto (fun s => Lag.covariance mark j z (Z s) (f s) * Lag.units mark z (Z s)) l
      (𝓝 (Lag.covariance mark j z q g * Lag.units mark z q)) := by
  refine Tendsto.mul (Tendsto.sub ?_ (Tendsto.mul ?_ ?_)) ?_
  · exact test h fun x => (hf (Lag.core j z x)).mul_const (Lag.product j z mark x)
  · exact test h fun x => hf (Lag.core j z x)
  · exact test h fun _ => tendsto_const_nhds
  exact tendsto_finsetProd _ fun i _ =>
    ((test h (g := Lag.pairTest mark (z.get i).2.1)
      (f := fun _ => Lag.pairTest mark (z.get i).2.1) fun _ => tendsto_const_nhds).sqrt.inv₀
        (Real.sqrt_pos.mpr (hp i)).ne')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Origin
end
