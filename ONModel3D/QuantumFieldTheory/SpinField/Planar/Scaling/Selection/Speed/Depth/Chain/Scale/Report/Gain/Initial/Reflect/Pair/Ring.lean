module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Lift.Value

/-! The same pair charge applies on the coarse and fine tables for a distant exceptional ring. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Readout

open MeasureTheory Finset Reference Carrier
open NonGaussian Stress.Fixed Critical
open Recovery.Letter (Word Sensor)
open Recovery.Letter.Restart (Repeated)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Carrier.Spin (cellValue)
open scoped Classical

local notation "Ω" => SpinConfiguration 2
local notation "moveBox" => StatisticalMechanics.move

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {f g a : (Site → A) → ℝ} {r u l s t ℓ : ℕ} {x y z : Site}
    {ν : ProbabilityMeasure Ω} {P : Sensor A 0 ℓ} {p : Letters A}
    {κ δ H U V : ℝ}

variable {b : (Site → A) → ℝ} {c R : ℕ} {K D : ℝ}

theorem exterior_ring (hν : IsFreeBoundaryState betaChi ν) (hc : Wall.Cuts ν H)
    (hp : Reported ν p P κ δ) (hf : Reads (box r) f) (hb : Reads (box R \ box c) b)
    (hr : r < t) (ht : t ≤ c) (hK : 0 ≤ K)
    (h : Wall.Split ν (width ℓ*t) (width ℓ*c) K D) :
    expect p (f*b) ≤ K * expect p f * expect p b +
      H * (D * Wall.cost 0 (width ℓ*t) (cellValue P f)) := by
  have hread : Reads (moveBox 0 (box r)) f := by rwa [Wall.zero_box]
  have hlocal := hread.localize P (Lift.combine_le ℓ hr)
  rw [smul_zero] at hlocal
  have ht₀ : 0 < width ℓ*t := Nat.mul_pos (width_pos ℓ) (by omega)
  have htc := Nat.mul_le_mul_left (width ℓ) ht
  have hU := h.residual hν ht₀ htc hK hlocal
  have hd : Disjoint (box c) (box R \ box c) := Finset.disjoint_sdiff
  have hd' := hd.mono_left (Cut.box_subset (hr.le.trans ht))
  have ho := Lift.outer hb hd.symm P (Lift.le_combine ℓ c)
  have h₁ := hU.single hν hc (ht₀.trans_le htc) (hf.value_bounded P) (hb.value_bounded P)
    (fun σ => (hb.value_unit P σ).1) (fun σ => (hb.value_unit P σ).2) ho
  rw [hf.value_mean hp,hb.value_mean hp] at h₁
  exact (hf.pair hb hd' hp).trans_le h₁

theorem Endpoints.ring (h : Endpoints P l s U f)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Wall.Cuts ν H) (hp : Reported ν p P κ δ)
    (hb : Reads (box R \ box c) b) (hr : 8*l ≤ c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : Wall.Split ν (width ℓ*(8*l)) (width ℓ*c) K D) :
    expect p (f*b) ≤ K * expect p f * expect p b + H*(D*(H^2*U^2)) := by
  have := h.height
  refine (exterior_ring hν hc hp h.read hb (by omega) hr hK hs).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.cost hc) hD)
    (zero_le_one.trans hc.one)

open Recovery.Layer.Band
open UniqueCFT.Report (Law)

variable {M ℓ' : ℕ} {Q : Sensor A 0 ℓ'} {q : Letters A} {κ' δ' : ℝ}
    (T : Site → Word A M → Law A)

theorem Endpoints.fine_ring (h : Endpoints Q l s U f)
    (hν : IsFreeBoundaryState betaChi ν) (hc : Wall.Cuts ν H)
    (hp : Reported ν p P κ δ) (hq : Reported ν q Q κ' δ')
    (he : Q.read = (Tree.one P M T).output.read) (hw : width ℓ' = width ℓ*width M)
    (hb : Reads (box R \ box c) b) (hr : width M*(8*l) ≤ c) (hK : 0 ≤ K) (hD : 0 ≤ D)
    (hs : Wall.Split ν (width ℓ*(width M*(8*l))) (width ℓ*c) K D) :
    expect p (Lift.along T f*b) ≤ K * expect q f * expect p b + H*(D*(H^2*U^2)) := by
  have hf := Lift.reads T h.read
  rw [Lift.region_box] at hf
  have h₁ : Tree.combine (4*l) M < width M*(8*l) := by
    have := h.height
    exact (Lift.combine_le M (by omega : 4*l < 4*l+1)).trans_lt
      ((Nat.mul_lt_mul_left (width_pos _)).mpr (by omega))
  have h₂ := exterior_ring hν hc hp hf hb h₁ hr hK hs
  rw [Lift.value T h.read he,Lift.expected T h.read he hp hq,← Nat.mul_assoc,← hw] at h₂
  exact h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h.cost hc) hD) (zero_le_one.trans hc.one)))

end Readout

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
