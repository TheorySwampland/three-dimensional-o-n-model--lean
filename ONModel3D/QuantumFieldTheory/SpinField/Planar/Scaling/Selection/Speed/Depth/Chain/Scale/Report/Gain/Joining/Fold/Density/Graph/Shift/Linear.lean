module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Shift.Select
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Stack

/-! Package both signed comparisons without discarding their common bounded drift coefficients. Any measurable time selection is then a single bounded linear operation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift

open Filter Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move Secant
open Network.Flow (Frame Wide)
open scoped Topology
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5400


open Resolve (Both branch branch_bound)
variable {V P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace P]
    {e : P → ℤ} {ρ : ℝ}

open Resolve (pair pair_bound branch_measured priced scale)

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {D H : ℤ → Family ℕ X V} {p : Family ℕ X V}

def Encoded (ρ : ℝ) (D : ℤ → Family ℕ X V) (A : Family ℕ X (Both V)) : Prop :=
  ∀ s n x j, branch j (A s n x) = ρ^j.natAbs • D j s n x

theorem pair_congruence {P Q P' Q' : Family ℕ X V} (hw : PositiveScale l w)
    (h : Modulo l w v P P') (h' : Modulo l w v Q Q') :
    Modulo l w v (pair P Q) (pair P' Q') :=
  (Move.read_modulo (G := V × V) (ContinuousLinearMap.inl ℝ V V) hw h).add
    (Move.read_modulo (G := V × V) (ContinuousLinearMap.inr ℝ V V) hw h')

theorem signed (hw : PositiveScale l w) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (hf : Period.Parallel l w v (fun i => D (i:ℤ)) (fun i => H (i:ℤ)))
    (hb : Period.Parallel l w v (fun i => D (-(i:ℤ))) (fun i => H (-(i:ℤ)))) :
    ∃ A B, Encoded ρ D A ∧ Encoded ρ H B ∧ BoundedCoeff l A ∧ BoundedCoeff l B ∧
      Modulo l w v A B := by
  obtain ⟨k,hk⟩ := (priced hρ).exists
  obtain ⟨U,U',hu,hu',ha,ha',hm⟩ := hf k hk.period
  obtain ⟨W,W',hw₀,hw₁,hc,hc',hm'⟩ := hb k hk.period
  let L := scale (E := V) hk
  have h₁ := Move.read_modulo L hw hm
  have h₂ := Move.read_modulo L hw hm'
  refine ⟨pair (Move.read L U) (Move.read L W),pair (Move.read L U') (Move.read L W'),
    branch_measured (Z := D) hk hu hw₀,branch_measured (Z := H) hk hu' hw₁,
    pair_bound (bounded_linear L ha) (bounded_linear L hc),
    pair_bound (bounded_linear L ha') (bounded_linear L hc'),?_⟩
  exact pair_congruence hw h₁ h₂

theorem project {A : Family ℕ X (Both V)} (he : Measurable e) (L : V →L[ℝ] Table.Map P)
    (h : Encoded ρ D A) (s n : ℕ) (x : Fin n → X) (i : P) :
    Move.read (select he L) A s n x i = ρ^(e i).natAbs * L (D (e i) s n x) i := by
  change select he L (A s n x) i = _
  rw [select_apply,h s n x (e i),map_smul]
  rfl

theorem linear (hw : PositiveScale l w) (hρ : ρ ∈ Set.Ioo (0:ℝ) 1)
    (he : Measurable e) (L : V →L[ℝ] Table.Map P)
    (hf : Period.Parallel l w v (fun i => D (i:ℤ)) (fun _ => p))
    (hb : Period.Parallel l w v (fun i => D (-(i:ℤ))) (fun _ => p)) :
    ∃ A : Family ℕ X (Table.Map P), BoundedCoeff l A ∧
      Modulo l w v A (Move.read ((weigh he hρ).comp L) p) ∧
      ∀ s n x i, A s n x i = ρ^(e i).natAbs * L (D (e i) s n x) i := by
  obtain ⟨A,B,ha,hb,hA,_,hm⟩ := signed (H := fun _ => p) hw hρ hf hb
  refine ⟨_,bounded_linear (select he L) hA,?_,project he L ha⟩
  refine (Move.read_modulo (select he L) hw hm).trans
    ((Close.of_diag fun s n x => Table.ext fun i => ?_).modulo v)
  exact project he L hb s n (fun _ => x) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Shift
end
