module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Visibility.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Template.Configuration

/-! Analyticity of the magnetic Gram function for two independently moving words transports membership in a closed space from any open patch of a fixed colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility

open Critical QFTInfra.Foundation Filter MeasureTheory
open Selection.Letter.Packet.Field
open Equator.Rigid (normalizedKernel normalizedLaw)
open Stress.Insertion.Radial (Good state)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Atom Interior packet radial raw)
open Plane.Vertex (Joint unit chart)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open Scalar (Test)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ c : ℝ} {a : Test Q c} {n : ℕ}
local notation "G₀" => Stress.magneticExtension (normalizedKernel Q)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "μ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)
variable (s : Radial.System Q Δ)


open QFTInfra.CFT
open Stress (magneticExtension_spin)
open Stress.Insertion.Radial (inner_state pairing spin Word good_open external)
open Current.Lattice.Identify (Upward upward_open power_analytic inversion_analytic
  exists_upward mem_of_analytic_diagonal)

variable {m : ℕ}

include s in
theorem analytic (hk : FirstZero.Ball.Analytic (normalizedKernel Q))
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) {x : Config 2 n} {y : Config 2 m}
    (hx : Good x) (hy : Good y) :
    AnalyticAt ℝ (fun z : Config 2 n × Config 2 m =>
      ⟪state G₀ Δ l z.1,state G₀ Δ k z.2⟫) (x,y) := by
  have hl (i : Fin n) : AnalyticAt ℝ (fun z : Config 2 n × Config 2 m => z.1 i) (x,y) :=
    ((ContinuousLinearMap.proj i : Config 2 n →L[ℝ] Point 2).comp
      (ContinuousLinearMap.fst ℝ _ _)).analyticAt (x,y)
  have hr (i : Fin m) : AnalyticAt ℝ (fun z : Config 2 n × Config 2 m => z.2 i) (x,y) :=
    ((ContinuousLinearMap.proj i : Config 2 m →L[ℝ] Point 2).comp
      (ContinuousLinearMap.snd ℝ _ _)).analyticAt (x,y)
  have hw : AnalyticAt ℝ (fun z : Config 2 n × Config 2 m =>
      ∏ i, radius (inversion (z.1 i)) ^ (2 * Δ)) (x,y) :=
    Finset.analyticAt_fun_prod _ fun i _ =>
      (power_analytic (hx.2.1 i) Δ).comp
        (f := fun z : Config 2 n × Config 2 m => z.1 i) (x := (x,y)) (hl i)
  let j (z : Config 2 n × Config 2 m) : Config 2 (n+m) := Fin.append (inversion ∘ z.1) z.2
  have hj : AnalyticAt ℝ j (x,y) := by
    refine AnalyticAt.pi (Fin.addCases (fun i => ?_) (fun i => ?_))
    · simpa only [j,Fin.append_left,Function.comp_def] using
        (inversion_analytic (hx.2.1 i)).comp
          (f := fun z : Config 2 n × Config 2 m => z.1 i) (x := (x,y)) (hl i)
    · simpa only [j,Fin.append_right] using hr i
  have hK := (hk (n+m) (Fin.append l k) (j (x,y))
    ((hx.word l).joint_distinct (hy.word k))).comp (f := j) (x := (x,y)) hj
  refine (hw.mul hK).congr ?_
  filter_upwards [((good_open n).prod (good_open m)).mem_nhds
    (show (x,y) ∈ {z | Good z} ×ˢ {z | Good z} from ⟨hx,hy⟩)] with z hz
  rw [inner_state s.geometry.conformal l hz.1 k hz.2,pairing,spin,magneticExtension_spin,
    ← Word.scale_outer]
  rfl

include s in
theorem extend (hk : FirstZero.Ball.Analytic (normalizedKernel Q)) (l : Fin n → Fin 2)
    (M : Submodule ℝ E) (hm : IsClosed (M : Set E))
    (hu : ∀ y : Config 2 n, Good y → Upward y → state G₀ Δ l y ∈ M)
    {x : Config 2 n} (hx : Good x) : state G₀ Δ l x ∈ M := by
  obtain ⟨y,hy,hp⟩ := exists_upward n
  let z := inversion ∘ y
  have hz : Good z := (external l hy.1 hy.2).good
  have ht : Upward z := by
    intro i
    have hi := zero_lt_one.trans (hy.2 i)
    exact mul_pos (inv_pos.mpr (pow_pos hi 2)) (hp i)
  refine mem_of_analytic_diagonal (Selection.Network.Template.good_preconnected n)
    (state G₀ Δ l) (fun _ hw => analytic s hk l l hw hw) M hm ⟨z,hz,?_⟩ x hx
  refine mem_interior_iff_mem_nhds.mpr ?_
  filter_upwards [hz.eventually,(upward_open n).mem_nhds ht] with p hg hp
  exact hu p hg hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Visibility
end
