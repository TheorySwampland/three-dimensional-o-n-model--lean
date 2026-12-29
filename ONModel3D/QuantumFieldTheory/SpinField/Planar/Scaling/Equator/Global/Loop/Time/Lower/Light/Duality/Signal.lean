module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Signal.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Light.Duality.Signal.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Probe.Read

/-! # The marked cycle on the four physical coordinates of the central slab -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open UniqueCFT.Entropy
open Average.Defect (Layout)
open Light.Slab
open Light.Slab.Cancellation (offsets mem_offsets)
open Recovery.Plane.Balance.Heat.Board


open Recovery.Plane.Defect

variable {g : Layout} {J s₀ C M m n H : ℕ} {K : ℕ → ℝ} {ρ : ℝ}
  {B E : Finset Sweep.Site}

/-- The filtered product around the time circle is exactly the value
on the four marked coordinates of the middle strip. -/
theorem signal (h : g.Fits J K s₀ C M ρ m B E) (hJ : 0 < J)
    (R : Plate.Probe n) (hB : R.sites ⊆ B) (p : (ℤ → ℂ) →ₗ[ℂ] ℂ)
    (hp : Cancellation m H p) (a c : ℕ+) (U : Space.Rect n g.T.val g.d g.u)
    (he : g.u.val = g.b₀.val/2+(g.h+1)+g.b₀.val/2) :
    let d := Cell.board g.d a g.u c false
    let read := fun x y => R.read (x ∘ Atlas.pick g a c) (y ∘ Atlas.pick g a c)
    let Z := Column.pair g.d a g.u c n U
    (∑ j ∈ offsets m, ∑ r ∈ offsets m, ∑ s ∈ offsets m, ∑ t ∈ offsets m,
        (p (Pi.single j 1) * star (p (Pi.single r 1)) * star (p (Pi.single s 1)) *
          p (Pi.single t 1)) *
        ∏ i : Fin g.T.val, Side.pulse d n read g.L j r s t i.val (Z i) (Z (i+1))) =
      (probes g R p).value g.T g.d g.h
        (Inner.middle n g.T g.d g.u g.h (g.b₀.val/2) he U) := by
  intro d read Z
  rw [Signal.expansion g R hp]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun r hr =>
    Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht => congrArg₂ (· * ·) rfl ?_
  have hpulse := h.period
  have hfirst (x : ℤ) (hx : x ∈ offsets m) :
      ∃ i : Fin g.T.val, (i.val:ℤ) = 2*(g.L:ℤ) - 2*x := by
    have := (mem_offsets.mp hx).trans_lt h.depth_room
    exact ⟨⟨(2*(g.L:ℤ) - 2*x).toNat,by omega⟩,Int.toNat_of_nonneg (by omega)⟩
  have hlast (x : ℤ) (hx : x ∈ offsets m) :
      ∃ i : Fin g.T.val, (i.val:ℤ) = 6*(g.L:ℤ) - 1 + 2*x := by
    have := (mem_offsets.mp hx).trans_lt h.depth_room
    exact ⟨⟨(6*(g.L:ℤ) - 1 + 2*x).toNat,by omega⟩,Int.toNat_of_nonneg (by omega)⟩
  obtain ⟨i₁,h₁⟩ := hfirst j hj
  obtain ⟨i₂,h₂⟩ := hfirst r hr
  obtain ⟨i₃,h₃⟩ := hlast s hs
  obtain ⟨i₄,h₄⟩ := hlast t ht
  rw [Side.pulse_product d n read Z i₁ i₂ i₃ i₄ h₁ h₂ h₃ h₄]
  have hv := probe_read h hJ R hB p a c U he
  rw [hv (0,0) j i₁ (by simpa using h₁),hv (1,0) r i₂ (by simpa using h₂),
    hv (0,1) s i₃ (by simpa using h₃),hv (1,1) t i₄ (by simpa using h₄)]
  simp [read,Z]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
