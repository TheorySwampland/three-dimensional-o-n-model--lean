module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Integral.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Sound

/-! A measured density table supplies a single orbit for both signs of time. For every admissible point the field can be compared directly with the finite sum of actual arms and their measured columns. -/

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

open Time (Margin extent)
open Resolve (Both)
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]

variable [Fintype ι] [DiscreteMeasurableSpace ι]
    {N : Tuning κ} {r : ℕ} {H : Flow.Family → ℝ}
    {δ θ : ℝ}
    {J : ℕ → ℝ} {d : ℕ → X}

variable {s : F.Solvable ι N r o H}
    {U : Family ℕ X (X →L[ℝ] (ι → ℝ))}
    {Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))}
    {γ : ℝ}

def Covered (F : Frame κ) (N : Tuning κ) (p : Hulled) :=
  Flow.Room.SoundAt F N F.bound p ∧ count F p ≤ N.depth

omit [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem covered {p : Hulled} (a : Flow.Room.Ample F N F.bound) (hf : Flow.Fit F)
    (hp : Flow.Slot.Placement F (1/3)) (hq : ∃ t : ℤ, p.2.2.val = F.period^t)
    (hw : F.Tuned p.1) (he : Flow.Room.Entry F.protect F.ratio.val p.2 (F.finer N.finer) p.1) :
    Covered F N p := by
  obtain ⟨S,hg,hs⟩ := a.margins.grid
  exact ⟨a.soundAt hf hp hq hw he,(he.count hg (Flow.Room.of_fit hf)).trans_eq hs.symm⟩

def Observed (s : F.Solvable ι N r o H) (l : Filter ℕ) (w : ℕ → ℝ) (α : Wide) (δ γ : ℝ)
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (q : Family ℕ X (Table.Map F.Tone)) (U : Family ℕ X (X →L[ℝ] (ι → ℝ)))
    (Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled))) : Prop :=
  ∀ n M : ℕ, ∀ C₀ : ℝ, ∀ᶠ b : ℕ in atTop, ∀ᶠ t in l, ∀ m ≥ n,
    ∀ x y : X, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ (a : ℤ) (p : Hulled), |(a:ℝ)| ≤ C₀*window w t →
      extent F p ≤ C₀*window w t → Covered F N p →
      |Resolve.branch a (Y t n (fun _ => x)) y p -
        γ^a.natAbs * weight F α δ p * coeff n
          (packet s α R q U t m x y a (depth w b t) p)| ≤ w t^M

def Field (data : s.PeriodData) (h : Margin F δ) (α u : Wide) (θ : ℝ)
    (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X (Table.Map F.Tone))
    (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (U : Family ℕ X (X →L[ℝ] (ι → ℝ))) : Prop :=
  ∀ {γ : ℝ}, γ ∈ Set.Ioo (0:ℝ) 1 →
    ∃ (Y : Family ℕ X (Both (X →L[ℝ] Table.Map Hulled)))
      (Z : Family ℕ X ((X →L[ℝ] Fin r → ℝ) →L[ℝ] Both (X →L[ℝ] Table.Map Hulled))),
      BoundedCoeff l Y ∧
      Evaluates l w q (Exterior.contour X s α u γ (value h s α u θ)) Z ∧
      Modulo l w v Y (Series.apply Z (outer_response data.project U)) ∧
      Observed s l w α δ γ R q U Y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Term
end
