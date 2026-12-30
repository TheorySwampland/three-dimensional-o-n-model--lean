module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Total.Window
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabTrace
import Mathlib.Topology.Sequences

/-! The same magnetic isometry represents independent real time windows at every spatial resolution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift

open Critical Critical.Interaction Filter MeasureTheory
open Critical.Vacuum (moment moment_make make)
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open Equator.Rigid (line)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Probe (average average_self)
open scoped InnerProductSpace Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : ℂ → H →L[ℂ] H} {Ω : H} {B : Cut → H →L[ℂ] H}
open Equator.Rigid.Special.Axis.Probe (Letter Slice level_pos level_top)

open Critical.Vacuum (pairing reverseAdjoint adjointLetter)
open UniqueCFT.GNS.Spectrum.Wick (SameGram Total)

section Window
variable {hm : RepresentsMoments Q M} {T : Probe.Traces hm} (h : Wick T C Ω B)

def Wick.pulseWindow (w : Slice) {c : ℝ} (hc : 0 < c) : H →L[ℂ] H :=
  average h.clock w.smooth.continuous w.compact (B (cut w.b hc))

theorem Wick.pulseWindow_self (w : Slice) {c : ℝ} (hc : 0 < c) :
    IsSelfAdjoint (h.pulseWindow w hc) :=
  average_self h.clock _ _ (h.self _)

@[simp] theorem Wick.pulseWindow_asWindow (b : Letter) {c : ℝ} (hc : 0 < c) :
    h.pulseWindow b.asWindow hc = h.pulse b hc := rfl

def Wick.productWindow (n : ℕ) (w : List Slice) : H →L[ℂ] H :=
  (w.map fun b => h.pulseWindow b (level_pos n)).prod

@[simp] theorem Wick.productWindow_asWindow (n : ℕ) (w : List Letter) :
    h.productWindow n (w.map Letter.asWindow) = h.product n w := by
  simp only [Wick.productWindow, Wick.product, List.map_map, Function.comp_def, Wick.pulseWindow_asWindow]

theorem Wick.productWindow_star (n : ℕ) (w : List Slice) :
    star (h.productWindow n w) = h.productWindow n w.reverse := by
  induction w with
  | nil => exact ContinuousLinearMap.adjoint_one
  | cons b w ih =>
    have hs : star (h.productWindow n (b :: w)) =
        star (h.productWindow n w) * star (h.pulseWindow b (level_pos n)) :=
      ContinuousLinearMap.adjoint_comp _ _
    rw [hs, (h.pulseWindow_self b _).star_eq, ih, List.reverse_cons]
    simp only [Wick.productWindow, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]

end Window

variable {S : LatticeFamily} {η c R : ℝ}
    (hS : IsRawField S) (hg : Growth η c R) (hη : 0 < η) (hc : 0 < c)
    (hR : 0 < R) (hQ : Q ∈ family S) (hline : Strict (line Q) η)
variable (hM : Reconstructs Q M W) {T : Probe.Traces hM.1}
    (h : Wick T C Ω B) (hd : cyclic C Ω B = ⊤)

include hS hg hη hc hR hQ hline h hd

theorem Wick.window_word_limit {k : ℕ} (b : Fin k → Slice) (c : ℕ → Fin k → ℝ)
    (hz : ∀ n i, 0 < c n i)
    (htop : ∀ i, Tendsto (fun n => c n i) atTop atTop) :
    Tendsto (fun n => ⟪Ω,(List.ofFn (fun i => h.pulseWindow (b i) (hz n i))).prod
      Ω⟫_ℂ) atTop (𝓝 (moment W (List.ofFn fun i => (b i).entry))) := by
  obtain ⟨A,hA⟩ := Wick.controlled hS hg hη hc hR hQ hline h hd (fun i => (b i).b) hz
  have ho := Wick.ordered hS hQ hM h (fun i => (b i).b) hz htop
  obtain ⟨hs,hsc,hsm⟩ := Transfer.separated_plane_test
    (fun i => (b i).b.spatial_smooth) (fun i => (b i).b.spatial_compact)
    (fun i => (b i).b.spatial_mass)
  obtain ⟨ht',htc⟩ := Transfer.separated_time_test (fun i => (b i).smooth)
    (fun i => (b i).compact)
  obtain ⟨hg,hgc,heq⟩ := Transfer.separated_smear_data (fun i => (b i).smooth)
    (fun i => (b i).b.spatial_smooth) (fun i => (b i).compact)
    (fun i => (b i).b.spatial_compact)
  let f (i) := JointField.complexify (b i).test
  have hw (X : Config 2 k) : SchwartzMap.productTensor f X = ((∏ i, (b i).test (X i) : ℝ) : ℂ) := by
    rw [SchwartzMap.productTensor_apply,Complex.ofReal_prod]
    rfl
  have hlim := ho.distribution h.clock hA hs.continuous hsc hsm ht'.continuous htc hg hgc heq hM hw
  change Tendsto _ _ (𝓝 (moment W (make (fun i => (b i).b.color) f)))
  rw [moment_make]
  refine hlim.congr fun n => ?_
  exact Transfer.realValue_average h.clock (fun i => B (cut (b i).b (hz n i)))
    (fun i => (b i).smooth.continuous) (fun i => (b i).compact)

private theorem productWindow_pair_schedules (u v : List Slice) {j k : ℕ → ℕ}
    (hj : Tendsto j atTop atTop) (hk : Tendsto k atTop atTop) :
    Tendsto (fun n => ⟪h.productWindow (j n) u Ω,h.productWindow (k n) v Ω⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Slice.entry))) := by
  let b := Fin.append u.reverse.get v.get
  let c (n : ℕ) : Fin (u.reverse.length + v.length) → ℝ :=
    Fin.append (fun _ => (j n : ℝ)+1) (fun _ => (k n : ℝ)+1)
  have hz (n i) : 0 < c n i := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right] <;> exact level_pos _

  have htop (i) : Tendsto (fun n => c n i) atTop atTop := by
    induction i using Fin.addCases <;> simp only [c,Fin.append_left,Fin.append_right]
    · exact level_top.comp hj
    · exact level_top.comp hk
  have hlim := Wick.window_word_limit hS hg hη hc hR hQ hline hM h hd b c hz htop
  have hb : (List.ofFn fun i => (b i).entry) = (u.reverse ++ v).map Slice.entry := by
    change List.ofFn (Slice.entry ∘ b) = _
    rw [← List.map_ofFn]
    unfold b
    rw [List.ofFn_fin_append,List.ofFn_get,List.ofFn_get]
  rw [hb] at hlim
  refine hlim.congr fun n => ?_
  have hlst : (List.ofFn fun i => h.pulseWindow (b i) (hz n i)) =
      (List.ofFn fun i => h.pulseWindow (u.reverse.get i) (level_pos (j n))) ++
      (List.ofFn fun i => h.pulseWindow (v.get i) (level_pos (k n))) := by
    rw [← List.ofFn_fin_append]
    apply congrArg List.ofFn
    funext i
    induction i using Fin.addCases <;> simp only [b,c,Fin.append_left,Fin.append_right]
  have hlist (w : List Slice) (m : ℕ) :
      (List.ofFn fun i => h.pulseWindow (w.get i) (level_pos m)) =
        w.map (fun b => h.pulseWindow b (level_pos m)) := by
    simpa only [List.map_ofFn,Function.comp_def] using
      congrArg (List.map fun b => h.pulseWindow b (level_pos m)) (List.ofFn_get w)
  rw [hlst,hlist,hlist,List.prod_append]
  change ⟪Ω,(h.productWindow (j n) u.reverse * h.productWindow (k n) v) Ω⟫_ℂ = _
  rw [← h.productWindow_star,ContinuousLinearMap.star_eq_adjoint,mul_apply_eq_comp,
    ContinuousLinearMap.adjoint_inner_right]

/-- The product-filter limit retains the Gram entry when both cutoffs are sent to infinity independently. -/
theorem productWindow_pair_limit (u v : List Slice) :
    Tendsto (fun nm : ℕ × ℕ => ⟪h.productWindow nm.1 u Ω,h.productWindow nm.2 v Ω⟫_ℂ)
      atTop (𝓝 (moment W ((u.reverse ++ v).map Slice.entry))) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro j hj
  exact productWindow_pair_schedules hS hg hη hc hR hQ hline hM h hd u v
    (Margin.natPair_fst_tendsto.comp hj) (Margin.natPair_snd_tendsto.comp hj)

theorem productWindow_cauchy (w : List Slice) : CauchySeq (fun n => h.productWindow n w Ω) := by
  apply Margin.cauchy_of_inner_limit
  exact (Complex.continuous_re.tendsto _).comp
    (productWindow_pair_limit hS hg hη hc hR hQ hline hM h hd w w)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} (hr : A.IsRegular) (had : ∀ i, A.adjoint i = i)
    (hw : A.Represents W) (hW : IsWightmanMultiplet W)

include hr had hw hW

theorem strong_window_limit (I : E →ₗᵢ[ℂ] H)
    (hI : ∀ w : List Letter, Tendsto
      (fun n => h.product n w Ω) atTop
      (𝓝 (I (A.vector (w.map Letter.entry))))) (w : List Slice) :
    Tendsto (fun n => h.productWindow n w Ω) atTop
      (𝓝 (I (A.vector (w.map Slice.entry)))) := by
  choose X hX using fun u => cauchySeq_tendsto_of_complete
    (productWindow_cauchy hS hg hη hc hR hQ hline hM h hd u)
  let a (u : List Slice) := A.vector (u.map Slice.entry)
  have hGram : SameGram a X := by
    intro u v
    have h := (productWindow_pair_limit hS hg hη hc hR hQ hline hM h hd u v).comp
      tendsto_atTop_diagonal
    have he : moment W ((u.reverse ++ v).map Slice.entry) = ⟪a u,a v⟫_ℂ := by
      change _ = ⟪A.vector (u.map Slice.entry),A.vector (v.map Slice.entry)⟫_ℂ
      rw [← Equator.Projection.Reeh.pairing_vector hr had hw,pairing,Probe.Traces.reverse_entry,List.map_append]
    rw [he] at h
    exact tendsto_nhds_unique ((hX u).inner (𝕜 := ℂ) (hX v)) h
  have hentry (u : List Letter) : (u.map Letter.asWindow).map Slice.entry = u.map Letter.entry := by
    simp only [List.map_map, Function.comp_def, Letter.asWindow_entry]
  let htotal := Transfer.letter_total hr had hw hW
  have hdense : Total a := by
    apply Dense.mono _ htotal
    apply Submodule.span_mono
    rintro _ ⟨u,rfl⟩
    exact ⟨u.map Letter.asWindow, congrArg A.vector (hentry u)⟩
  let J := hGram.isometry hdense
  have hJ : J.toContinuousLinearMap = I.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext_on htotal
    rintro _ ⟨u,rfl⟩
    change J (A.vector (u.map Letter.entry)) = I (A.vector (u.map Letter.entry))
    have hu : Tendsto (fun n => h.product n u Ω) atTop
        (𝓝 (X (u.map Letter.asWindow))) :=
      (hX (u.map Letter.asWindow)).congr fun n =>
        DFunLike.congr_fun (h.productWindow_asWindow n u) Ω
    have he : a (u.map Letter.asWindow) = A.vector (u.map Letter.entry) := congrArg A.vector (hentry u)
    calc
      _ = J (a (u.map Letter.asWindow)) := congrArg J he.symm
      _ = X (u.map Letter.asWindow) := hGram.isometry_apply hdense _
      _ = _ := tendsto_nhds_unique hu (hI u)
  have hw' : I (a w) = X w := by
    rw [← show J (a w) = I (a w) from DFunLike.congr_fun hJ (a w)]
    exact hGram.isometry_apply hdense w
  change Tendsto _ _ (𝓝 (I (a w)))
  rw [hw']
  exact hX w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Lift
end
