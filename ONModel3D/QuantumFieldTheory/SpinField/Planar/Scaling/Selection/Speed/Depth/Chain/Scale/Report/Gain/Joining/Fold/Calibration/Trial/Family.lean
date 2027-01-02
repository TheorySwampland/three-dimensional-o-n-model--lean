module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Seam.Complete

/-! Repackage a single simultaneous charge statement without recursing through the ambient calibration data. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

open Chain.Scale.Report.Gain.Joining
open Network Acceleration
open Start.Transfer.RealArc (Rates)
set_option maxHeartbeats 750000

structure InsertionFamily (I : Type) {κ₃ : Type} (F : Flow.Frame κ₃) (N : Flow.Tuning κ₃)
    (privateWidth width radius child outer : ℝ) (starts regular arcs : Prop)
    (full : starts → regular → ∀ B : ℝ, 0 ≤ B → ℝ → Rates → ℝ → I → Type)
    (paid : ∀ (b : starts) (a : regular) (B₁ B₂ : ℝ) (h : 0 ≤ B₁),
      Flow.Room.Ample F N B₁ → Start.Contact.Setup F N width →
      Start.Transfer.Bulk.Size F width radius B₂ →
      ∀ (C : Rates) (M : ℝ), (∀ i, full b a B₁ h width C M i) → Prop) where
  nonempty : Nonempty I
  base : starts
  analytic : regular
  along : arcs
  narrow : privateWidth+child < radius
  wide : width+radius*outer ≤ radius
  B₁ : ℝ
  B₂ : ℝ
  positive : 0 ≤ B₁
  room : Flow.Room.Ample F N B₁
  size : F.protect*B₂ ≤ (radius-privateWidth-child)/4
  privateSetup : Start.Contact.Setup F N privateWidth
  privateSize : Start.Transfer.Bulk.Size F privateWidth radius B₂
  setup : Start.Contact.Setup F N width
  bulk : Start.Transfer.Bulk.Size F width radius B₂
  C₁ : Rates
  C₂ : Rates
  M₁ : ℝ
  M₂ : ℝ
  privateSeam : ∀ i, full base analytic B₁ positive privateWidth C₁ M₁ i
  seam : ∀ i, full base analytic B₁ positive width C₂ M₂ i
  uniform : paid base analytic B₁ B₂ positive room setup bulk C₂ M₂ seam

theorem InsertionFamily.of_balance (I : Type) {κ₃ : Type} (F : Flow.Frame κ₃) (N : Flow.Tuning κ₃)
    (privateWidth width radius child outer : ℝ) (starts regular arcs : Prop)
    (full : starts → regular → ∀ B : ℝ, 0 ≤ B → ℝ → Rates → ℝ → I → Type)
    (paid : ∀ (b : starts) (a : regular) (B₁ B₂ : ℝ) (h : 0 ≤ B₁),
      Flow.Room.Ample F N B₁ → Start.Contact.Setup F N width →
      Start.Transfer.Bulk.Size F width radius B₂ →
      ∀ (C : Rates) (M : ℝ), (∀ i, full b a B₁ h width C M i) → Prop)
    (w : Nonempty I ∧
      ∃ (h : starts) (ha : regular), arcs ∧ privateWidth+child < radius ∧ width+radius*outer ≤ radius ∧
      ∃ (B₁ B₂ : ℝ) (hB : 0 ≤ B₁) (room : Flow.Room.Ample F N B₁),
      F.protect*B₂ ≤ (radius-privateWidth-child)/4 ∧
      Start.Contact.Setup F N privateWidth ∧ Start.Transfer.Bulk.Size F privateWidth radius B₂ ∧
      ∃ (setup : Start.Contact.Setup F N width) (bulk : Start.Transfer.Bulk.Size F width radius B₂)
        (C₁ C₂ : Rates) (M₁ M₂ : ℝ)
        (_ : ∀ i, full h ha B₁ hB privateWidth C₁ M₁ i)
        (seam : ∀ i, full h ha B₁ hB width C₂ M₂ i),
      paid h ha B₁ B₂ hB room setup bulk C₂ M₂ seam) :
    Nonempty (InsertionFamily I F N privateWidth width radius child outer starts regular arcs full paid) := by
  obtain ⟨hn,hy₀,hy,hr,hs₁,hs₂,B₁,B₂,hB,hA,hsize,hS₁,hB₁,hS,hB',C₁,C₂,M₁,M₂,A₁,A',hU⟩ := w
  exact ⟨⟨hn,hy₀,hy,hr,hs₁,hs₂,B₁,B₂,hB,hA,hsize,hS₁,hB₁,hS,hB',C₁,C₂,M₁,M₂,A₁,A',hU⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
