module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Window.Record

/-! In both reflected copies, decode exactly the original grouped probabilities at the genuine daughter views. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror

open Finset MeasureTheory Critical Reference Network Network.Flow
open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Selection.Letter.Packet.Sensor (D)
open Selection.Letter.Packet.Field (child)
open Letter.Period.Magnetic.Report (Grading)
open Letter.Period.Magnetic.Initial.Window (View)
open Precision.Chart.Child (indices)
open Precision.Visit (chartLayout dilation_width dilation parent together flatten_word)
open Recovery.Letter (Word)
open Experiment.Reading (groupedReader)
open Translation.Placement (Index Decoder tests)
open Recovery.Smooth.Exterior.Ball (values)
open Equator.Rigid (normalizedLaw)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {Q : FieldLaw 2} {Δ : ℝ}
    {m R K N : ℕ} {v : Site} {V : Finset Site} {u b : ℝ}
    (ℓ : ℕ) (hV : V ⊆ box N) (hd : (Recovery.Letter.Bump.mesh N).val ≤ (Slot.scale F ℓ).val)
    (hp : ∃ p : ℤ, (Recovery.Letter.Bump.mesh N).val = F.period^p)
    (hb : ∀ x : ↥V, ‖Letter.Period.Magnetic.Report.center (m := N)
        ⟨x.val,hV x.property⟩‖ + (Recovery.Letter.Bump.mesh N).val / 2 ≤ b)
    (h₀ : ∀ x ∈ V, x-v ∉ box (Square.erase K (m+R+1))) (hk : 2 ≤ K)
    (hu : u < 1/2) (G : Grading F m)
local notation "M₀" => chartLayout ℓ hV hd hp hb
local notation "D₀" => exterior m R v N
local notation "B₀" => Subtype.val (dilation F ℓ N)
local notation "L₀" => together (M₀) (Precision.Chart.Child.layout ℓ G hu (Equiv.toEmbedding (indices m)))

def field (Δ : ℝ) (m N : ℕ) (V : Finset Site)
    (l : Fin (V.card * (box m).card)) (ω : Field 2) :=
  let i := finProdFinEquiv.symm l
  child Δ m (child Δ N ω (V.equivFin.symm i.1).val) (indices m i.2).val

theorem field_view {μ : FieldLaw 2} (hμ : Stress.ConformalLaw μ Δ)
    (l : Fin (V.card * (box m).card)) :
    View μ Δ ((L₀).scale l) ((L₀).center l) (field Δ m N V l) := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  have he : field Δ m N V (finProdFinEquiv (i,j)) =
      fun ω => child Δ m (child Δ N ω (V.equivFin.symm i).val) (indices m j).val := by
    funext ω
    simp only [field,Equiv.symm_apply_apply]
  rw [he]
  exact Precision.Visit.joint_view hμ hu ℓ G hV hd hp hb i j

def pattern (a : Decoder Index (Word A m)) (Δ : ℝ) (R : ℕ) (v : Site) (hk : 2 ≤ K)
    (x : ↥V → Word A m) (s : Probe → ℝ) :=
  ∏ i : ↥V, ((Occupied.Window.channel a Δ R v hk).read s i.val).mass (x i)

variable (a : Decoder Index (Word A m)) (x : ↥V → Word A m)
    {T : Reader A} (ha : ∀ ω, a.law (values tests ω) = (groupedReader T Δ m).law ω)

theorem measurable_pattern (Δ : ℝ) : Measurable (pattern a Δ R v hk x) :=
  Finset.measurable_prod _ fun i _ => (Occupied.Window.channel a Δ R v hk).measurable i.val (x i)

include h₀ ha in
theorem pattern_record (N : ℕ) (ω : Field 2) :
    pattern a Δ R v hk x (record Δ m R v N ω) =
      ∏ l, (T.law (field Δ m N V l ω)).mass (flatten_word (Precision.Visit.panel x) l) := by
  rw [← finProdFinEquiv.prod_comp (fun l =>
    (T.law (field Δ m N V l ω)).mass (flatten_word (Precision.Visit.panel x) l)),
    Fintype.prod_prod_type]
  symm
  refine Fintype.prod_equiv V.equivFin.symm _ _ fun i => ?_
  let j := V.equivFin.symm i
  change _ = (a.law (Occupied.Window.coordinates Δ m (m+R+1) v j.val hk
    (Reference.Reflection.read (reflectedAt Δ)
      (center Δ m (Square.size (m+R+1)) v (D Δ m (D Δ N ω)))))).mass (x j)
  rw [Occupied.Window.coordinates_center hk (h₀ j j.property),shrink_after,ha]
  change _ = ∏ l : ↥(box m), (T.law (child Δ m (child Δ N ω j.val) l.val)).mass (x j l)
  exact Fintype.prod_equiv (indices m) _ _ fun l => by
    simp only [field,flatten_word,Precision.Visit.panel,Equiv.symm_apply_apply,j]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Mirror
end
