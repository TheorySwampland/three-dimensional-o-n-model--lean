module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Printed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Total
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Layer.Price

/-! The weighted chart at every width has the prescribed physical slice and unweights to the same printed table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print

open Network.Flow Network.Flow.Mark
open Network.Flow.Mark.Book (key apply_entry)
open Speed.Depth.Radial.Magnetic.Word
open MvPowerSeries Matrix
open scoped Classical

variable {κ R J : Type} [Fintype κ] [CommRing R] [Algebra ℝ R]
    [CommRing J] [Algebra ℝ J] {F : Network.Flow.Frame κ}
    {L : Space R →ₗ[R] R} {U : Space J →ₗ[J] J} {φ : R →+* J}


open Network.Flow (Wide Steady)

variable {ι : Type}

def scaled (F : Network.Flow.Frame κ) (X : Family → R) (β : ℝ) (t : F.Tone) : R :=
  algebraMap ℝ R (Layer.load F β t)⁻¹ * X t.val.val

omit [Fintype κ] in
theorem unweight (F : Network.Flow.Frame κ) (X : Family → R) (β : ℝ) (t : F.Tone) :
    algebraMap ℝ R (Layer.load F β t) * scaled F X β t = X t.val.val := by
  rw [scaled,← mul_assoc,← map_mul,mul_inv_cancel₀ (Layer.load_pos F β t).ne',map_one,one_mul]

omit [Fintype κ] in
theorem weight {X : Family → R} {Y : Family → J}
    (hs : ∀ x, φ (algebraMap ℝ R x) = algebraMap ℝ J x)
    (h : ∀ w, Legal F.protect F.ratio.val w.2 → F.Tuned w → φ (X w) = Y w)
    (β : ℝ) (t : F.Tone) : φ (scaled F X β t) = scaled F Y β t := by
  rw [scaled,map_mul,hs,h _ t.val.property.1 t.property]
  rfl

omit [Fintype κ] in
theorem scaled_slice {V : Family → ℝ} {o : F.Tables}
    (hV : Steady F.cost F.period_pos o V) (η : Wide) (t : F.Tone) :
    scaled F V η.val t = F.slice o η.width t := by
  have ht := congrFun (hV η) t.val.val
  rw [F.value_label] at ht
  change (Layer.load F η.val t)⁻¹ * V _ = o (η.width,t.val)
  rw [← ht]
  exact inv_mul_cancel_left₀ (Layer.load_pos F η.val t).ne' _

theorem original {b : Book κ} {L : Space (MvPowerSeries ι ℝ) →ₗ[MvPowerSeries ι ℝ] MvPowerSeries ι ℝ}
    {U : Space ℝ →ₗ[ℝ] ℝ} {D : Module.End (MvPowerSeries ι ℝ) (κ → MvPowerSeries ι ℝ)}
    {X : Family → MvPowerSeries ι ℝ} {V : Family → ℝ} {o : F.Tables}
    (h : Aligned constantCoeff L U) (hp : b.Printed L D F X)
    (hq : b.Printed U (change constantCoeff D) F V) (hV : Steady F.cost F.period_pos o V)
    (η : Wide) (t : F.Tone) :
    constantCoeff (scaled F X η.val t) = F.slice o η.width t :=
  (weight h.scalar (fun _ hw ht => same (h.printed hp) hq hw ht) η.val t).trans
    (scaled_slice hV η t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Print
end
