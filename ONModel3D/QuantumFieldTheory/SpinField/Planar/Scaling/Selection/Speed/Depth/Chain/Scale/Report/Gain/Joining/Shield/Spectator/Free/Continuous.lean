module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Dilation
import Mathlib.Tactic.Linarith

/-! Evaluate a moving table against a continuous spin interpolation. At each drawing the labels and the incidence relation are locally constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free

open QFTInfra.Foundation Critical NonGaussian MeasureTheory Filter Network Finset
open Equator.Rigid (normalizedKernel normalizedLaw axialUnit Measured)
open Stress (position)
open Stress.Fixed (Observable IsBoundedObservable)
open Network.Diagram (Shape Data Branch Leg Chain first last center size Valid endpoints marks Drawing)
open Mobius (Table Ball)
open Mobius.Table (Clean Moved Mesh Priced Kit tree kids extent Converges sample)
open scoped Topology Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {hν : IsFreeBoundaryState betaChi ν} {A B Δ D H q : ℝ} {s : Shape} {x : Data s}
    {κ : Type} [Fintype κ] {k : Kit κ} {O : Set (Point 2)}

theorem eval_tendsto {I : Type} {l : Filter I} {T : I → Table} {U : Table}
    {f : I → Fin 2 × Point 2 → ℝ} {g : Fin 2 × Point 2 → ℝ}
    (h : Converges l T U O)
    (hf : ∀ (i : Fin 2) {v : I → Point 2} {w : Point 2}, Tendsto v l (𝓝 w) →
      Tendsto (fun j => f j (i,v j)) l (𝓝 (g (i,w)))) :
    Tendsto (fun j => MvPolynomial.eval (f j) (T j)) l (𝓝 (MvPolynomial.eval g U)) := by
  obtain ⟨J,_,n,d,c,c₀,x,x₀,ht,hu,hc,hx,_,_⟩ := h
  simp only [ht,hu,map_sum,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C,
    Table.monic,map_prod,MvPolynomial.eval_X]
  refine tendsto_finsetSum _ fun j _ => (hc j).mul (tendsto_finsetProd _ fun a _ => ?_)
  exact hf (d j a) (tendsto_pi_nhds.mp (hx j) a)

theorem continuous_eval (h : Table.Sound (normalizedKernel Q) Δ k A B)
    (f : Ω → Fin 2 × Point 2 → ℝ)
    (hf : ∀ i, Continuous fun z : Ω × Point 2 => f z.1 (i,z.2)) :
    Continuous fun z : Drawing A B s × Ω => MvPolynomial.eval (f z.2) (reading Q Δ k B z.1.val) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  let E : Set (Drawing A B s × Ω) := {y | (∀ i, kids B y.1.val i = kids B z.1.val i) ∧
    ∀ i, (y.1.val.1 i).2.2 = (z.1.val.1 i).2.2}
  have hv : Tendsto (fun y : Drawing A B s × Ω => y.1.val) (𝓝 z) (𝓝 z.1.val) :=
    (continuous_subtypeVal.comp continuous_fst).continuousAt
  have hx : z.1.val ∈ Diagram.Weight.validClosure A B s := subset_closure z.1.property
  have hlabel : ∀ᶠ y in 𝓝 z.1.val, ∀ i, (y.1 i).2.2 = (z.1.val.1 i).2.2 := by
    refine eventually_all.mpr fun i => ?_
    have hh : Continuous fun x : Data s => (x.1 i).2.2 := by fun_prop
    exact hh.continuousAt.eventually (IsOpen.mem_nhds (isOpen_discrete {(z.1.val.1 i).2.2}) rfl)
  have he : E ∈ 𝓝 z := hv.eventually
    ((Table.kids_stable (by linarith only [h.protect]) h.ratio hx).and hlabel)
  let l : Filter E := comap Subtype.val (𝓝 z)
  have hw : Tendsto (Subtype.val : E → Drawing A B s × Ω) l (𝓝 z) := tendsto_comap
  have hr : Set.range (Subtype.val : E → Drawing A B s × Ω) ∈ 𝓝 z := by rwa [Subtype.range_val]
  have hk : Kit.Converges l (fun _ => k) k :=
    ⟨fun _ _ => tendsto_const_nhds,fun _ => rfl,fun _ => rfl,h.inside,h.outside⟩
  have hK : Table.Kernels l (fun _ => normalizedKernel Q) (normalizedKernel Q) :=
    fun n i v v₀ hi ht => (h.regular n i v₀ hi).tendsto.comp ht
  have hs := Table.symmetric h.conformal
  have H := Converges.prod (kids B z.1.val none) (fun j _ =>
    Table.tree_converges h.protect h.ratio hx (hv.comp hw)
      (fun y : E => y.property.1) (fun y : E => y.property.2)
      (tendsto_const_nhds (x := Δ)) hk hK (fun _ => hs) hs (Fintype.card (Branch s)) j)
    fun _ hi _ hj hij => Table.kids_apart h.protect h.ratio hx hi hj hij
  refine (tendsto_comap'_iff hr).mp ?_
  have hf' (i : Fin 2) {v : E → Point 2} {w : Point 2} (hh : Tendsto v l (𝓝 w)) :
      Tendsto (fun y : E => f y.val.2 (i,v y)) l (𝓝 (f z.2 (i,w))) :=
    ((hf i).tendsto _).comp (((continuous_snd.tendsto z).comp hw).prodMk_nhds hh)
  refine (eval_tendsto H (f := fun y : E => f y.val.2) (g := f z.2) hf').congr fun y => ?_
  change _ = MvPolynomial.eval (f y.val.2) (reading Q Δ k B y.val.1.val)
  rw [reading,y.property.1]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Free
end
