module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Terminal.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Local.Control

/-! All annular reports used in the same ready word form a single sensed experiment within the prescribed polynomial budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal

open Critical Reference Network Finset TreeJet WordJet
open Real (exp)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Flow.Mark (Book)
open Magnetic.Word.Geometry (Ready)
open Contact (Words)
open Survey (Index)
open Relay.Layout (Readout level domain)
open Absolute (actual list placed Realizes)
open Lag.Puncture (original source)
open scoped Classical

variable {κ A X : Type} [Fintype κ] [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Flow.Frame κ} {b : Book κ} {R ρ r : Spacing}
    {t : F.Tone} {u : Words t} {m N j B n k s l P D : ℕ}
    {K : Channel (width m) A} {U : ℤ → Expansion ℕ A X}
    {lab : Fin 2 → A → ℝ} {x : X} {σ δ ε H A₂ C : ℝ}
    {h : Relay.Layout.Context K N j B n 0 R ρ F b ε r}
    {f : ℕ → Readout A Direction m N j ρ} {Q : Model (↥(domain m j) → A)}
    {a : Index (list b t l u) → Location.Index b n}

def rings (m N j : ℕ) (ρ : Spacing) (F : Flow.Frame κ) (r : Spacing)
    (z : Location.Index b n) :=
  TreeJet.Layout.sensor m N ρ j (actual F r z)

theorem family (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (ha : Realizes b r t l u a) (hu : Ready ε t l u) :
    Entry.Family K j (Entry.cost N j) (domain m j) Set.univ
      (fun i => rings m N j ρ F r (a i)) := by
  refine ⟨fun i => ((placed h (a i)).sensor h.interior).mono (Set.subset_univ _) le_rfl,?_⟩
  intro i z he
  exact Finset.disjoint_coe.mp ((ha.separate h hu he).mono
    ((placed h (a i)).sensor h.interior).localize ((placed h (a z)).sensor h.interior).localize)

omit [Fintype κ] in
theorem length (b : Book κ) (t : F.Tone) (l : ℕ) (u : Words t) :
    Fintype.card (Index (list b t l u)) = u.card := by
  rw [Fintype.card_fin,list,List.length_map,Multiset.length_toList]

theorem faithful [Nonempty A] (h : Relay.Layout.Context K N j B n 0 R ρ F b ε r)
    (ha : Realizes b r t l u a) (hu : Ready ε t l u) (hj : u.card ≤ j)
    (hd : Layout.budget m N ≤ D)
    (hs : StableLaw K D j k (Arm.test σ k j) δ (exp (-A₂*j)) Q) :
    Q.Faithful (Kernel.independent (fun i => sample h (a i))) k
      (Arm.test σ k j) δ (exp (-A₂*j)) := by
  have h₁ : 1 ≤ D := by unfold Layout.budget at hd; omega
  have h₂ := Entry.family_sensed hd h.plan.start.large (family h ha hu)
    ((length b t l u).trans_le hj)
  exact hs (P := (family h ha hu).read) (Nat.le_mul_of_pos_left _ h₁) h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Terminal
end
