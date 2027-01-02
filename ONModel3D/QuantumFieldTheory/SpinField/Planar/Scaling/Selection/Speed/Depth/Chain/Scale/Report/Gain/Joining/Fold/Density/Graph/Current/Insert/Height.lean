module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Current.Insert.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Contact.Halo.Enclose
import Mathlib.Tactic.Linarith

/-! The old diagram, the new arm and their union have a common height bound. In particular the inner word never pays for an outer arm a second time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert

open Filter Finset Network
open Network.Flow (Frame Wide Hulled)
open Real (exp log)
open scoped Topology Classical
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 5100

variable {κ ι : Type} {F : Frame κ}

def inside (F : Frame κ) (b : Fin F.ends.count) (p : Face ι) :=
  F.limb b (place p)

def attached (F : Frame κ) (b : Fin F.ends.count) (p : Face ι) :=
  Flow.join p.2.2.1.1 (inside F b p)

def length (F : Frame κ) (b : Fin F.ends.count) :=
  Time.fixedCost (F.ends.inner b) F.ends.unit

def reach (F : Frame κ) (b : Fin F.ends.count) (p : Face ι) :=
  length F b + Time.extent F p.2.2.1 + ((p.2.1:ℝ)+1)*log F.ratio.val

theorem length_nonneg (F : Frame κ) (b : Fin F.ends.count) : 0 ≤ length F b :=
  Time.fixedCost_nonneg _ _

theorem outside (F : Frame κ) (b : Fin F.ends.count) (p : Face ι) :
    Time.extent F p.2.2.1 ≤ reach F b p := by
  have h₁ := length_nonneg F b
  have h₂ := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℝ) p.2.1) zero_le_one)
    (Real.log_nonneg F.ratio_ge)
  unfold reach
  linarith only [h₁,h₂]

theorem fits (F : Frame κ) (b : Fin F.ends.count) (p : Face ι) :
    Time.Enclosed F (reach F b p) p.2.2.1.2.1 (inside F b p) := by
  let q := p.2.2.1.2
  let n := p.2.1
  have h : Time.Fits (Time.extent F p.2.2.1) q := Time.fits_pad _ _ _
  have h₀ := Touch.Halo.stack F h n
  have h₁ := (h.sink F (n+1)).template F (F.ends.inner b) F.ends.unit
  have h₂ := length_nonneg F b
  have h₃ := Real.log_nonneg F.ratio_ge
  rw [show inside F b p = Flow.join (Flow.ring (F.sink n q) n)
    ((F.ends.inner b).at F.ends.unit (F.sink (n+1) q)) from by
      simp only [inside,place,Flow.Room.tag,Frame.limb,Flow.arm,Frame.sink,n,q,Nat.cast_add,Nat.cast_one]]
  unfold reach
  refine (h₀.mono ?_).join (h₁.mono ?_)
  · unfold n
    linarith only [h₂,h₃]
  rw [Nat.cast_add,Nat.cast_one]
  unfold length n
  linarith only

theorem diagram_delay {t : Face ι → Flow.Family} {c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ p, Time.height F (t p) ≤
      c + Time.extent F p.2.2.1 + ((p.2.1:ℝ)+1)*log F.ratio.val) :
    Controlled F (fun b => Shift.stamp F (b.1,t b)) := by
  refine controlled hc fun b => ?_
  have h := Shift.stamp_bound F b.1 (t b)
  rw [Nat.cast_natAbs,Int.cast_abs] at h
  exact h.trans (add_le_add (ht b) le_rfl)

theorem delays (F : Frame κ) (b : Fin F.ends.count) (ι : Type) :
    Controlled F (fun p : Face ι => Shift.stamp F (p.1,p.2.2.1.1)) ∧
    Controlled F (fun p : Face ι => Shift.stamp F (p.1,inside F b p)) ∧
    Controlled F (fun p : Face ι => Shift.stamp F (p.1,attached F b p)) := by
  have h₁ (p : Face ι) : Time.Enclosed F (reach F b p) p.2.2.1.2.1 p.2.2.1.1 :=
    (Time.enclosed_pad _ _ _).mono (outside F b p)
  have h₂ (p : Face ι) : 0 ≤ reach F b p := (Time.height_nonneg _ _).trans (outside F b p)
  have hc := add_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (length_nonneg F b)
  refine ⟨diagram_delay hc fun p => ?_,diagram_delay hc fun p => ?_,diagram_delay hc fun p => ?_⟩
  · simpa only [reach,add_assoc] using (h₁ p).bound (h₂ p)
  · simpa only [reach,add_assoc] using (fits F b p).bound (h₂ p)
  simpa only [attached,reach,add_assoc] using ((h₁ p).join (fits F b p)).bound (h₂ p)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Insert
end
