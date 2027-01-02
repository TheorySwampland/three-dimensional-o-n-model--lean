module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Gram

/-! At base time a the period j of the arm and the column at j+a are sampled together. Nonoccurring relative periods contribute zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open scoped Topology Classical

variable {κ X P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace P] [MeasurableSpace Q]
    {F : Frame κ} {l : Filter ℕ} {w : ℕ → ℝ}
    {v : Family ℕ X X} {q : Family ℕ X (Table.Map F.Tone)}

open Real (exp)


open Network.Flow (Hulled Tuning)
variable {ι : Type} [MeasurableSpace ι]
    {V V' : Hulled → Prop}

open Flow.Room (tag)
open Network.Flow.Joint.Density (bridgeMatrix)
open Meet.Resolvent (Sequence)
variable {o : F.Tables} {α : Wide}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

open PowerSeries (C)

open Frame (Place)
open Flow.Room (Opens Terminal)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

variable [Fintype ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {H : Flow.Family → ℝ}
    (s : F.Solvable ι N r o H) {δ θ : ℝ}
    {J : ℕ → ℝ} {d : ℕ → X}

def columnAt (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : Family ℕ X (X →L[ℝ] (ι → ℝ))) (u : ℕ) (x y : X) (t : ℤ) (i : ι) : Direction :=
  PowerSeries.mk fun n => Density.Phase.column R U t u n (fun _ => x) y i

def incident (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (u m : ℕ) (x : X) (a j : ℤ)
    (p : Hulled) (i : ι) :=
  let l := Time.back F.long (F.octave p.2.2.val) j
  if armTime F p l = j then
    raw s (Read.word o α R q u m x a)
      (fun t => Arm.inverse (bridgeMatrix F (Read.word o α R q u m x (a+t)) 0))
      (fun t => Ratio.factor o α R q u m x (a+t) N.finer) l i p
  else 0

def packet (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (u m : ℕ) (x y : X) (a : ℤ) (b : ℕ) (p : Hulled) :=
  ∑ j ∈ Icc (-(b:ℤ)) (b:ℤ), ∑ i,
    incident s α R q u m x a j p i * columnAt R U u x y (j+a) i

theorem packet_coeff (α : Wide) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (u m : ℕ) (x y : X) (a : ℤ) (b : ℕ) (p : Hulled) (n : ℕ) :
    coeff n (packet s α R q U u m x y a b p) =
      ∑ j ∈ Icc (-(b:ℤ)) (b:ℤ), ∑ d ∈ range (n+1), ∑ i,
        coeff d (incident s α R q u m x a j p i) *
          Density.Phase.column R U (j+a) u (n-d) (fun _ => x) y i := by
  rw [packet,map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_sum]
  simp only [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    columnAt,PowerSeries.coeff_mk]
  rw [sum_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
