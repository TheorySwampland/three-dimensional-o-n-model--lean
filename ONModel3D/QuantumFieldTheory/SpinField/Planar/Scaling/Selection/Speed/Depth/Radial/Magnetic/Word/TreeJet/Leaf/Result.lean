module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Cost

/-! Apply a paid clipping estimate to any common cylinder containing the thin-ring inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Network Network.Diagram
open Network.Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready scene)
open Filter Finset WordJet PowerSeries Real Reference
open Meet.Mixing (mean)
open Survey (allowance)
open Profile (base)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Flow.Frame κ}
    {b : Book κ} {t : F.Tone}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : Type} [Fintype A] [MeasurableSpace A]
    {l : Filter ℕ} {P : ℕ → ℝ} {N : ℕ → ℕ}
    {a j k s : ℕ} {B L ε c C : ℝ}
    {R : ℕ → F.Tone → ℝ}
    {Y : ℕ → Signal.Mark → ℕ × Finset Site}
    {m : Fin 2 → A → ℝ} {q : ℕ → ℤ → Letters A}
    {U : ℤ → Expansion ℕ A X}
    {r : Realization b t}




open TreeJet (Baseline Consistent)
open TreeJet.Leaf (Observed)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {v : ℕ} {K : Channel (width v) A} {C₀ α δ : ℝ}

omit [Fintype κ] [DecidableEq κ] in
theorem Trimmed.observe (h : Trimmed K Y m q U l F b P N ε C C₀ α δ c B k)
    (he : ∀ s n S, base ∘ Profile.test U s n (S := S) = mean (q s n) S) :
    ∀ᶠ s in l, ∀ t, F.size t ≤ P s →
      ∀ j ∈ Icc (Meet.Weight.start C (F.size t)) (N s),
      ∀ x, ‖x‖ ≤ 1 → ∀ w, Ready ε t j w →
      let W := marks b t j w
      ∀ {S : Finset Site} (hb : Baseline U s (-(j:ℤ))),
        Consistent U s (-(j:ℤ)) →
        ∀ hi : ∀ i : Survey.Index W, TreeJet.Entry.support K (Y j (W.get i)) ⊆ S,
        Observed K (Y j) m x W hb hi k (Arm.test α k j) C₀ δ c B j := by
  filter_upwards [h] with s hs t ht j hj x hx w hw W S hb hc hi
  exact TreeJet.Leaf.observe K (Y j) m x W hb hi hc (he ..) (hs t ht j hj x hx w hw)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
