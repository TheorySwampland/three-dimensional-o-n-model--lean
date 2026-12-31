module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Jet.Reconstruct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Print.Tone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Scalar

/-! Compatible finite tables at every width. The two prints have
separate bounds and share the same finite arc coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint

open Letter.Period
open Letter.Period.Magnetic (Direction)
open Letter.Period.Magnetic.Print (scaled)
open Speed.Depth.Radial.Magnetic.Word
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)
open MvPowerSeries
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue_read)

variable {κ τ ι : Type} [Fintype ι] [DecidableEq ι]
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    {F : Frame κ} {H : Frame τ} {o : F.Tables} {p : H.Tables}
    {X Y : Family → MvPowerSeries ι ℝ}

def Tabulated (Z : ι → MvPowerSeries ι ℝ) (M : ℕ) (F : Frame κ)
    (X : Family → MvPowerSeries ι ℝ) : Prop :=
  ∀ (v : Wide), 0 < v.val → v.val ≤ 1/10 → ∀ c : Separated.Coordinate Z M, ∃ x : Table.Map F.Tone,
    ∀ i, x i = c.read (reduce Z M (scaled F X v.val i))

omit [Fintype ι] [DecidableEq ι] in
theorem reduce_widen {u v : ℝ} (t : F.Tone) :
    Real.exp (-(v-u) * F.size t) • reduce Z M (scaled F X u t) =
      reduce Z M (scaled F X v t) := by
  have he : Real.exp (-(v-u) * F.size t) * (Layer.load F u t)⁻¹ = (Layer.load F v t)⁻¹ := by
    refine mul_left_cancel₀ (Layer.load_pos F v t).ne' ?_
    rw [← mul_assoc,show Layer.load F v t * _ = Layer.load F u t from F.load_tone u v t,
      mul_inv_cancel₀ (Layer.load_pos F u t).ne',mul_inv_cancel₀ (Layer.load_pos F v t).ne']
  rw [← map_smul,scaled,scaled,Algebra.smul_def,← mul_assoc,← map_mul,he]

omit [Fintype ι] [DecidableEq ι] in
theorem chart_widen {u v : ℝ} (h : u ≤ v) (c : Separated.Coordinate Z M)
    (x : Table.Map F.Tone) (hx : ∀ i, x i = c.read (reduce Z M (scaled F X u i))) (i : F.Tone) :
    F.widen u v x i = c.read (reduce Z M (scaled F X v i)) := by
  rw [Frame.widen,Table.relax_apply_of_le _ _ _ h,hx,← reduce_widen Z M (u := u) (v := v),map_smul,smul_eq_mul]

theorem reconstruct {d : Direction ι (Space F H)} (hz : ∀ i, constantCoeff (Z i) = 0)
    (v : ℕ → Wide) (hv : ∀ k, 0 < (v k).val) (hle : ∀ k, (v (k+1)).val ≤ (v k).val)
    (hw : ∀ k, (v k).val ≤ 1/10)
    (ho : ∀ k, d.point k = base F H o p (v k).val)
    (hr : ∀ k, d.relax k = widen F H (v (k+1)).val (v k).val)
    (hX : ∀ (η : Wide) i, constantCoeff (scaled F X η.val i) = F.slice o η.width i)
    (hY : ∀ (η : Wide) i, constantCoeff (scaled H Y η.val i) = H.slice p η.width i)
    (ht : Tabulated Z M F X) (hu : Tabulated Z M H Y) :
    ∃ z : Direction.Representative d, ∀ k t, z.value Z M k (Table.eval t) =
      reduce Z M (Sum.elim (scaled F X (v k).val) (scaled H Y (v k).val) t) := by
  apply Direction.reconstruct d hz (fun k t =>
    reduce Z M (Sum.elim (scaled F X (v k).val) (scaled H Y (v k).val) t))
  · intro k t
    rw [ho,reduce,AlgHom.comp_apply,Separated.residue_project,residue_read]
    cases t with
    | inl i => exact hX (v k) i
    | inr i => exact hY (v k) i
  · intro k c
    obtain ⟨x,hx⟩ := ht (v k) (hv k) (hw k) c
    obtain ⟨y,hy⟩ := hu (v k) (hv k) (hw k) c
    refine ⟨pair (x,y),?_⟩
    rintro (i|i)
    · exact hx i
    · exact hy i
  intro k c x hx t
  rw [hr]
  cases t with
  | inl i =>
    rw [← left_apply,left_widen]
    exact chart_widen Z M (X := X) (hle k) c _ (fun j => (left_apply x j).trans (hx (.inl j))) i
  | inr i =>
    rw [← right_apply,right_widen]
    exact chart_widen Z M (X := Y) (hle k) c _ (fun j => (right_apply x j).trans (hx (.inr j))) i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint
end
