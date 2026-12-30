module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Pair.Probe
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A sequence of magnetic tables identifies the probe law through its
plain words. Only fixed coordinates of the tables need to be sampled. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify

open Filter Network Critical NonGaussian
open QFTInfra.Foundation (Point Config radius)
open Equator.Rigid (Measured axialUnit normalizedKernel Growth)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {κ : Type*} {F : Flow.Frame κ} {β : ℝ} {a : ℕ → Spacing}
    {z : ℕ → Table.Map F.Tone} {o : Table.Map F.Tone} {s₀ ℓ : ℝ}

/-- Recovery at each fixed plain word, with all table weights retained. -/
def Reads (hν : IsFreeBoundaryState betaChi ν) (F : Flow.Frame κ)
    (β : ℝ) (a : ℕ → Spacing) (z : ℕ → Table.Map F.Tone) : Prop :=
  ∀ t : F.Tone, Flow.Plain t.val.val →
    Tendsto (fun n => Flow.load F.ratio.val F.cost β t.val.val * z n t -
      lattice hν (a n) t.val.val) atTop (𝓝 0)

variable {hν : IsFreeBoundaryState betaChi ν}

theorem Reads.kernel (h : Reads hν F β a z) (hS : IsRawField S) (hp : p ≠ 0)
    (hw : Measured ν S p) (ha : Vanishing a) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop)
    (hl : Tendsto (fun j => law ν S (probeUnit ν S p) (a (σ j))) atTop (𝓝 Q))
    (hz : Tendsto (z ∘ σ) atTop (𝓝 o))
    {n : ℕ} (l : Fin n → Fin 2) (hn : n ≠ 0) {x : Config 2 n} (hx : Distant F x) :
    let t := label F l hn hx
    normalizedKernel Q n l x = Flow.load F.ratio.val F.cost β t.val.val * o t := by
  let t := label F l hn hx
  let c := Flow.load F.ratio.val F.cost β t.val.val
  have ht := label_limit hν hS hp hw (ha.comp hσ) hl l hn hx
  have hplain : Flow.Plain t.val.val := fun _ => rfl
  have he : Tendsto (fun j => c * z (σ j) t) atTop (𝓝 (normalizedKernel Q n l x)) := by
    simpa only [t,c,Function.comp_apply,sub_add_cancel,zero_add] using!
      ((h t hplain).comp hσ).add ht
  exact tendsto_nhds_unique he ((((Table.eval t).continuous.tendsto _).comp hz).const_mul c)

/-- Injectivity of the normalized kernels needs one open set of
configurations for each even degree at least four. -/
theorem Reads.identifies (h : Reads hν F β (mesh s₀ ℓ) z)
    (hS : IsRawField S) (hp : p ≠ 0) (hw : Measured ν S p) (hℓ : 0 < ℓ)
    (hne : (visit ν S p Q s₀ ℓ).NeBot) (hz : Tendsto z (visit ν S p Q s₀ ℓ) (𝓝 o)) :
    Chain.Scale.Cap.Identifies ν S p Q s₀ ℓ z o := by
  obtain ⟨_,hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hm := vanishing_mesh s₀ hℓ
  have := probe_visit_countablyGenerated hν hS hp hm Q
  obtain ⟨σ,hσ⟩ := (visit ν S p Q s₀ ℓ).exists_seq_tendsto
  obtain ⟨hσ',hlim⟩ := (tendsto_probe_visit_iff hν hS hp hm).mp hσ
  have hQ : Q ∈ clusterLaws ν S p := ⟨_,hm.comp hσ',hlim.1⟩
  refine ⟨fun _ => True,Eventually.of_forall fun _ => ⟨trivial,trivial⟩,?_⟩
  intro b hb _ hbz
  refine tendsto_of_subseq_tendsto fun c hc => ?_
  obtain ⟨k,P,hk,hP,_⟩ := probe_extract hν hS hp (hm.comp (hb.comp hc))
  have hd := hc.comp hk.tendsto_atTop
  have hcl : P ∈ clusterLaws ν S p := ⟨_,hm.comp (hb.comp hd),hP.1⟩
  have he : P = Q := by
    refine hg.eq_of_normalized hν hS hp hcl hQ fun n hn _ l => ?_
    obtain ⟨x,hx,hx'⟩ := window F n
    refine ⟨x,hx,?_⟩
    filter_upwards [hx'] with y hy
    have hn₀ : n ≠ 0 := by omega
    exact (h.kernel hS hp hw hm (hb.comp hd) hP.1 (hbz.comp hd) l hn₀ hy).trans
      (h.kernel hS hp hw hm hσ' hlim.1 (hz.comp hσ) l hn₀ hy).symm
  exact ⟨k,he ▸ hP.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify
end
