module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Drive.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Arithmetic

/-! The representative of a measured phase may depend on a common discount tending to one. Every operation is performed on one such representative for all its slots, before the window or accuracy is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 1536

open Filter Finset Meet Network Selection.Path Selection.Path.Series Move
open Network.Flow (Frame Wide)
open WordJet (Direction)
open PowerSeries (coeff)
open Real (exp log)
open scoped Topology Classical _root_.Ring

variable {X G E P Q : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace P] [MeasurableSpace Q]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {q : Family ℕ X E}
    {z₀ : E} {R : Family ℕ X (X →L[ℝ] G)} {M : E → G →L[ℝ] G}

open Term (Budget)
variable {I : Type} {m : Filter I} {D : Budget P}
    {K H : E → P → G → ℝ}

abbrev Reading (X P : Type) := ℕ → ℕ → X → X → P → Direction

variable {T U : I → Reading X P}

def Identifies (D : Budget P) (ε : ℝ) (z₀ : E) (K : E → P → G → ℝ)
    (W : E → (X →L[ℝ] G) →L[ℝ] X →L[ℝ] Table.Map P) : Prop :=
  ∀ᶠ z in 𝓝 z₀, ∀ (L : X →L[ℝ] G) y p, W z L y p = D.fee ε p * K z p (L y)

def Admits (l : Filter ℕ) (w : ℕ → ℝ) (D : Budget P) (ε : ℝ)
    (A : Family ℕ X (X →L[ℝ] Table.Map P)) (T : Reading X P) : Prop :=
  ∀ B : ℝ, ∀ᶠ t in l, ∀ n i, i ≤ n → ∀ x y p, D.valid p → D.span p ≤ B * window w t →
    A t i (fun _ => x) y p = D.fee ε p * coeff i (T t n x y p)

def Flexible (l : Filter ℕ) (w : ℕ → ℝ) (v : Family ℕ X X)
    (q : Family ℕ X E) (R : Family ℕ X (X →L[ℝ] G)) (z₀ : E)
    (m : Filter I) (D : Budget P) (K : E → P → G → ℝ) (T : I → Reading X P) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∀ᶠ i in m,
    ∃ (A : Family ℕ X (X →L[ℝ] Table.Map P))
      (W : E → (X →L[ℝ] G) →L[ℝ] X →L[ℝ] Table.Map P),
      Record l w v q R W A ∧ Identifies D ε z₀ K W ∧ Admits l w D ε A (T i)

theorem Flexible.congr (h : Flexible l w v q R z₀ m D K T)
    (hk : ∀ᶠ z in 𝓝 z₀, ∀ p x, K z p x = H z p x)
    (ht : ∀ᶠ i in m, ∀ s n x y p, D.valid p → T i s n x y p = U i s n x y p) :
    Flexible l w v q R z₀ m D H U := by
  intro ε hε
  filter_upwards [h hε,ht] with i hi ht
  obtain ⟨A,W,hA,hW,hw⟩ := hi
  refine ⟨A,W,hA,?_,?_⟩
  · filter_upwards [hW,hk] with z hz he L y p
    exact (hz L y p).trans (congrArg _ (he p (L y)))
  intro B
  filter_upwards [hw B] with s hs n j hj x y p hp hd
  rw [← ht s n x y p hp,hs n j hj x y p hp hd]

theorem Flexible.add (h : Flexible l w v q R z₀ m D K T)
    (h' : Flexible l w v q R z₀ m D H U) :
    Flexible l w v q R z₀ m D (fun z p x => K z p x + H z p x)
      (fun i s n x y p => T i s n x y p + U i s n x y p) := by
  intro ε hε
  filter_upwards [h hε,h' hε] with i hi hi'
  obtain ⟨A,W,hA,hW,ht⟩ := hi
  obtain ⟨A',W',hA',hW',ht'⟩ := hi'
  refine ⟨_,_,hA.add hA',?_,?_⟩
  · filter_upwards [hW,hW'] with z hz hz' L y p
    change W z L y p + W' z L y p = _
    rw [mul_add]
    exact congrArg₂ (· + ·) (hz L y p) (hz' L y p)
  intro B
  filter_upwards [ht B,ht' B] with s h₁ h₂ n j hj x y p hp hd
  change A s j (fun _ => x) y p + A' s j (fun _ => x) y p = _
  rw [map_add (coeff j),mul_add]
  exact congrArg₂ (· + ·) (h₁ n j hj x y p hp hd) (h₂ n j hj x y p hp hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Drive
end
