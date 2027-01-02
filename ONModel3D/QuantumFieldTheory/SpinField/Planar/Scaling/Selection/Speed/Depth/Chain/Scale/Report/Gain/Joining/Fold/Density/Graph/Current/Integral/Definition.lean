module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Address
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Contour
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Equation

/-! The static density and the measured table use different compensations for the same relative period. Only their normalized entries have to agree after the physical projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Network.Flow (Frame Wide Tuning Hulled)
open Resolve (Both branch)
open Real (exp log)
open Time (Margin)
open Term (Address budget)
open scoped Topology Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1536
set_option maxRecDepth 5100

open Network.Flow.Joint.Change (solution)
open Meet.Resolvent (Sequence)
open PowerSeries (coeff)
variable {κ ι X : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Flow.Family → ℝ}
    {B : F.Solvable ι N r o V} {α u : Wide} {δ θ γ ρ ε : ℝ}
    {l : Filter ℕ} {w J : ℕ → ℝ} {d : ℕ → X}
    {p q : Family ℕ X (Table.Map F.Tone)} {v : Family ℕ X X}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {f : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (ι → ℝ))}
    {m : FormalMultilinearSeries ℝ (Table.Map F.Tone) ((Fin r → ℝ) →L[ℝ] (Fin r → ℝ))}
    {K : Table.Map F.Tone → Address ι → ℝ} {T : Term.Sample X (Address ι)} {D : Hulled → Prop}

local notation "z₀" => F.slice o α.width
local notation "z₁" => F.slice o u.width
local notation "I₀" => F.widen α.val u.val
local notation "T₀" => atTable f z₁ p
local notation "M₀" => Series.identity ℕ X (Fin r → ℝ) + atTable m z₁ p

def Compatible [Nonempty κ] (B : F.Solvable ι N r o V) (α u : Wide) (h : Margin F δ)
    (K : Table.Map F.Tone → Address ι → ℝ) : Prop :=
  ∀ᶠ z in 𝓝 (F.slice o α.width), ∀ (a j : ℤ) (p : Hulled) (k : Fin r),
    ∑ i, ((Time.discount F (δ/2))^j.natAbs * (Term.pay F δ p * K z (a,j,p,i))) *
      Flow.entry i k (solution B u (F.widen α.val u.val z)) =
    (Time.discount F δ)^j.natAbs * (Term.compensate F δ p *
      (Time.density B h.unit h.arm).map (F.put o α.width z) (α,j,p.1,p.2,k))

def part (F : Frame κ) (δ γ : ℝ) (T : Term.Sample X (Address ι))
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (s m n : ℕ) (x y : X) (a : ℤ) (p : Hulled) (j : ℤ) :=
  ∑ e ∈ range (n+1), ∑ i, γ^a.natAbs * Term.pay F δ p * (Time.discount F (δ/2))^j.natAbs *
    coeff e (T s m x (a,j,p,i)) *
      Phase.column R U (j+a) s (n-e) (fun _ => x) y i

def Reads (l : Filter ℕ) (w : ℕ → ℝ) (F : Frame κ) (δ γ : ℝ) (D : Hulled → Prop)
    (T : Term.Sample X (Address ι)) (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (A : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))) : Prop :=
  ∀ n M : ℕ, ∀ C : ℝ, ∀ᶠ b : ℕ in atTop, ∀ᶠ s in l, ∀ m ≥ n,
    ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ (a : ℤ) (p : Hulled), |(a:ℝ)| ≤ C*window w s →
      Time.extent F p ≤ C*window w s → D p →
      |branch a (A s n (fun _ => x)) y p -
        ∑ j ∈ Icc (-(depth w b s:ℤ)) (depth w b s:ℤ), part F δ γ T R U s m n x y a p j| ≤ w s^M

def Measured [Nonempty κ] (data : B.PeriodData) (h : Margin F δ) (α u : Wide) (θ : ℝ)
    (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X) (q : Family ℕ X (Table.Map F.Tone))
    (D : Hulled → Prop) (T : Term.Sample X (Address ι))
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (U : Family ℕ X (X →L[ℝ] (ι → ℝ))) : Prop :=
  ∀ {γ : ℝ}, γ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ (A : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled)))
      (Z : Family ℕ X ((X →L[ℝ] Fin r → ℝ) →L[ℝ] Both (X →L[ℝ] Table.Map Hulled))),
      BoundedCoeff l A ∧
      Evaluates l w q (Exterior.contour X B α u γ (Term.value h B α u θ)) Z ∧
      Modulo l w v A (Series.apply Z (outer_response data.project U)) ∧ Reads l w F δ γ D T R U A

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Integral
end
