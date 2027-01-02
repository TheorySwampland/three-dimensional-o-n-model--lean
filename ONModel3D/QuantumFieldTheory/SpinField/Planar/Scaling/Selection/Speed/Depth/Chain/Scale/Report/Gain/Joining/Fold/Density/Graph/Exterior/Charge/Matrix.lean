module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Charge.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Line.Source

/-! Take the measured Gram inverse at the ratio of the two time discounts. Its finite rows recover the true inverse coefficients, while its analytic rows give the transposed source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge

open Filter MeasureTheory Network
open Network.Flow (Frame Wide Tuning Sphere Hulled)
open Time (Margin extent)
open Flow.Room (Ample)
open QFTInfra.Foundation (Point)
open Real (exp log)
open scoped Topology Classical

set_option maxHeartbeats 3600000
set_option maxRecDepth 4600
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 8192

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [Nonempty κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {δ θ : ℝ} {α u : Wide}

variable (a : Ample F N F.bound) (hf : Flow.Fit F)
    (h : Margin F δ) (s : F.Solvable ι N r o V)
local notation "D₁" => Time.density s h.unit h.arm
local notation "τ₀" => Time.discount F δ

open Resolve Meet Selection.Path Selection.Path.Series Move
open Meet.Resolvent (Sequence)
open scoped _root_.Ring

variable {s} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {γ η : ℝ} {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {q : Family ℕ X (Table.Map F.Tone)} {R₀ : Family ℕ X (X →L[ℝ] Fin r → ℝ)}
    {Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))}
    {B : Family ℕ X ((X →L[ℝ] Fin r → ℝ) →L[ℝ] Both (X →L[ℝ] Table.Map Hulled))}
    {A Z : Family ℕ X (Table.Map (ℤ × κ × κ))}
    {W : Table.Map F.Tone → Table.Map (ℤ × κ × κ)}
local notation "base₀" => F.slice o α.width
local notation "place₀" => F.put o α.width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open Flow.Joint.Density (bridgeMatrix)

def Effective (l : Filter ℕ) (w : ℕ → ℝ) (o : F.Tables) (α : Wide)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (q : Family ℕ X (Table.Map F.Tone))
    (ρ : ℝ) (A : Family ℕ X (Table.Map (ℤ × κ × κ))) :=
  ∀ C : ℝ, ∀ᶠ s in l, ∀ n i, i ≤ n → ∀ (x : X) (t : ℤ), |(t:ℝ)| ≤ C * window w s →
    ∀ d e : κ, row _ t (A s i (fun _ => x)) (d,e) =
      weight ρ t * PowerSeries.coeff i (Word.Arm.inverse (bridgeMatrix F (Read.word o α R q s n x t) 0) d e)

theorem matrix (data : s.PeriodData) (hα : α.val ≤ u.val)
    (ht : θ ∈ Set.Ioo (Time.discount F δ) 1) (hw : PositiveScale l w)
    (hq : BoundedCoeff l q) (ho : Tendsto (fun i => origin (q i)) l (𝓝 base₀))
    (hγ : γ ∈ Set.Ioo (0:ℝ) 1) (hi : η ∈ Set.Ioo (0:ℝ) γ)
    (hx : Line.Source l w v q (Prod.fst : ℤ × κ × κ → ℤ) (fun _ => 1)
      (fun z b => s.twin.map (place₀ z) (α,b.2))
      (fun s n x b => Word.Arm.inverse (bridgeMatrix F (Read.word o α R q s n x b.1) 0)
        b.2.1 b.2.2))
    (hb : Evaluates l w q (contour X s α u γ (Term.value h s α u θ)) B)
    (hy : BoundedCoeff l Y) (hr : BoundedCoeff l R₀)
    (hn : Modulo l w v Y (Series.apply B R₀)) :
    ∃ A, BoundedCoeff l A ∧ Effective l w o α R q (η/γ) A ∧
      Recovery.Forcing l w v q h s α u θ η R₀ (column a hf h α η γ A Y) := by
  have hρ : η/γ ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨div_pos hi.1 hγ.1,(div_lt_one hγ.1).mpr hi.2⟩
  obtain ⟨A,Z,W,ha,hz,hm,he,hp⟩ := hx hρ
  refine ⟨A,ha,?_,forcing a hf h data hα ht hw hq ho hγ hi ha hz hm ?_ hb hy hr hn⟩
  · intro C
    filter_upwards [hp C] with t ht n i hi x a he d e
    refine (row_apply (A t i (fun _ => x)) a (d,e)).trans ?_
    simpa only [mul_one,weight] using ht n i hi x (a,d,e) he
  intro z t
  refine Table.ext fun ⟨d,e⟩ => ?_
  rw [row_apply,he,mul_one]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Charge
end
