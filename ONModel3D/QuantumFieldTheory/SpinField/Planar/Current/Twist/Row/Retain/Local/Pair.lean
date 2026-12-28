module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Weak.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local.Shell

/-! Transfer of the reading with two marks from a charted graph to a
large free box. Only the upper comparison with the three-label source
is needed on the graph side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local

section

open MeasureTheory NonGaussian Bridge Threshold
open Bridge.Chain (Z Z_pos Z_top)
open Bridge.Sector (residual)
open Bridge.Occupation (double)
open Relative.Probe (frame)
open Height.Wave (Space)
open Long.Cone.State (Window place)
open Long.Cone.Local (wordAt pathUnit bulkOf Faithful faithful_word four_close
  through seen_paths quad quad_real quad_scale quad_mono read_quad ringOf)
open Qualification (amplitude amplitude_pos)
open Arrival
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {M n : ℕ} {r : ℝ}
  {S : Arrival} {T : Long.Cone.State.Arrival} {a b φ ψ : Space → ℝ}

def pathTolerance (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : ℝ :=
  min (1/3) (axial ν (2^n)*amplitude ν (2^n)^2/((n:ℝ)+1))

theorem pathTolerance_pos (hν : IsFreeBoundaryState betaChi ν) (n : ℕ) :
    0 < pathTolerance ν n := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  unfold pathTolerance
  positivity

structure Compared (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℝ)
    (n : ℕ) (S : Arrival) : Prop where
  ready : S.Ready 16 n
  radius : r < 16
  tests : Weak.Strong ν (Relative.Weak.State.ofGraph S.graph S.q S.P)
    (frame S.o n) (pathTolerance ν n)

theorem Compared.residual_le (hS : Compared ν r n S) (hν : IsFreeBoundaryState betaChi ν)
    (c x y d : S.I) (hc : c ∈ S.panel n) (hx : x ∈ S.panel n)
    (hy : y ∈ S.panel n) (hd : d ∈ S.panel n) :
    residual S.graph S.q (Pi.single c 1+double y) (Pi.single d 1+double x) -
      wordAt ν (S.loc c-S.o) (S.loc x-S.o) (S.loc y-S.o) (S.loc d-S.o) ≤
        axial ν (2^n)*amplitude ν (2^n)^2/((n:ℝ)+1) := by
  have he (u : S.I) (hu : u ∈ S.panel n) : S.P (S.loc u) = u :=
    hS.ready.left u (panel_subset le_rfl (mem_panel.mp hu))
  have h₁ := residual_source S.graph hS.ready.upper S.P (S.loc c) (S.loc x) (S.loc y) (S.loc d)
  rw [he c hc,he x hx,he y hy,he d hd] at h₁
  have hlen : (3:ℝ) ≤ (pathTolerance ν n)⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (pathTolerance_pos hν n)]
    simpa only [one_div] using
      (show pathTolerance ν n ≤ 1/3 from min_le_left _ _)
  have h₂ := hS.tests.source [S.loc c,S.loc y] [S.loc x] (by norm_num; exact hlen)
    (by
      intro z hz
      simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with (rfl|rfl)|rfl
      exacts [mem_panel.mp hc,mem_panel.mp hy,mem_panel.mp hx])
    _ (mem_panel.mp hc) _ (mem_panel.mp hd)
  rw [word_shift hν S.o] at h₂
  exact sub_le_iff_le_add'.mpr ((h₁.trans h₂).trans
    (add_le_add le_rfl (min_le_right _ _)))

theorem four_upper (hw : S.Ready M n) (hM : 16 ≤ M) (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r)
    (hb : Window b r) (hr : r < 16) {T : S.I → S.I → S.I → S.I → ℝ} {J : Site → Site → Site → Site → ℝ} {e : ℝ}
    (h : ∀ c x y d : S.I, c ∈ S.panel n → x ∈ S.panel n → y ∈ S.panel n → d ∈ S.panel n →
      T c x y d-J (S.loc c-S.o) (S.loc x-S.o) (S.loc y-S.o) (S.loc d-S.o) ≤ e) :
    (∑ c : S.I, a (place n S.o (S.loc c))*∑ x : S.I, φ (place n S.o (S.loc x))*∑ y : S.I, ψ (place n S.o (S.loc y))*∑ d : S.I, b (place n S.o (S.loc d))*T c x y d)-
      ∑ c ∈ box (16*2^n), a (place n 0 c)*∑ x ∈ box (16*2^n), φ (place n 0 x)*∑ y ∈ box (16*2^n), ψ (place n 0 y)*
        ∑ d ∈ box (16*2^n), b (place n 0 d)*J c x y d ≤
      e*(∑ d ∈ box (16*2^n), b (place n 0 d))*(∑ y ∈ box (16*2^n), ψ (place n 0 y))*(∑ x ∈ box (16*2^n), φ (place n 0 x))*
        ∑ c ∈ box (16*2^n), a (place n 0 c) :=
  window_upper (J := fun c => ∑ x ∈ box (16*2^n), φ (place n 0 x)*∑ y ∈ box (16*2^n), ψ (place n 0 y)*
      ∑ d ∈ box (16*2^n), b (place n 0 d)*J c x y d) hw hM ha hr fun c hc =>
    window_upper (J := fun x => ∑ y ∈ box (16*2^n), ψ (place n 0 y)*∑ d ∈ box (16*2^n), b (place n 0 d)*J (S.loc c-S.o) x y d) hw hM hφ hr
      fun x hx => window_upper (J := fun y => ∑ d ∈ box (16*2^n), b (place n 0 d)*J (S.loc c-S.o) (S.loc x-S.o) y d) hw hM hψ hr
        fun y hy => window_upper (J := J (S.loc c-S.o) (S.loc x-S.o) (S.loc y-S.o)) hw hM hb hr fun d hd => h c x y d hc hx hy hd

def wordSum (S : Arrival) (n : ℕ) (a φ ψ b : Space → ℝ) : ℝ :=
  ∑ c : S.I, a (place n S.o (S.loc c))*∑ x : S.I, φ (place n S.o (S.loc x))*∑ y : S.I, ψ (place n S.o (S.loc y))*
    ∑ d : S.I, b (place n S.o (S.loc d))*residual S.graph S.q (Pi.single c 1+double y) (Pi.single d 1+double x)

theorem word_near (hν : IsFreeBoundaryState betaChi ν) (hS : Compared ν r n S) (hT : T.Wide (Faithful ν) n)
    (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r) (hb : Window b r) (hL : 16 ≤ n) :
    wordSum S n a φ ψ b/pathUnit ν n ≤ Long.Cone.Local.wordSum T n a φ ψ b/pathUnit ν n+
      2*(((n:ℝ)+1)⁻¹*(bulkOf n 16 b*bulkOf n 16 ψ*bulkOf n 16 φ*bulkOf n 16 a)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hu : 0 < pathUnit ν n := by unfold pathUnit; positivity
  have hr : r ≤ (↑(16:ℕ):ℝ) := by norm_num; exact hS.radius.le
  have h₁ := four_upper (J := wordAt ν) hS.ready le_rfl ha hφ hψ hb hS.radius (hS.residual_le hν)
  have h₂ := abs_le.mp (four_close (J := wordAt ν) hT ha hφ hψ hb hr hL fun c x y d hc hx hy hd => faithful_word hν hT hc hx hy hd)
  have h₃ : wordSum S n a φ ψ b ≤ Long.Cone.Local.wordSum T n a φ ψ b+2*(axial ν (2^n)*amplitude ν (2^n)^2/((n:ℝ)+1)*
      (∑ d ∈ box (16*2^n), b (place n 0 d))*(∑ y ∈ box (16*2^n), ψ (place n 0 y))*(∑ x ∈ box (16*2^n), φ (place n 0 x))*
        ∑ c ∈ box (16*2^n), a (place n 0 c)) := by
    unfold wordSum Long.Cone.Local.wordSum
    linarith only [h₁,h₂.1]
  refine (div_le_div_of_nonneg_right h₃ hu.le).trans_eq ?_
  rw [add_div]
  congr 1
  simp only [pathUnit,bulkOf]
  field_simp

theorem word_quad (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q) (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x)
    (hb : ∀ x, 0 ≤ b x) : ENNReal.ofReal (wordSum S n a φ ψ b/pathUnit ν n) =
      quad ((medium hν n S hq).spot a) ((medium hν n S hq).mark φ) ((medium hν n S hq).mark ψ) ((medium hν n S hq).raw b)
        fun c x y d => ENNReal.ofReal (residual S.graph S.q (Pi.single c 1+double y) (Pi.single d 1+double x)) := by
  have hA := Threshold.axial_pos hν (2^n)
  have hB := amplitude_pos hν (2^n)
  have hv : (0:ℝ) < ((2:ℝ)^n)^3 := by positivity
  have h := quad_real (I := S.I) (A := fun c => a (place n S.o (S.loc c))/((((2:ℝ)^n)^3)^2*axial ν (2^n)))
    (Φ := fun c => φ (place n S.o (S.loc c))/(((2:ℝ)^n)^3*amplitude ν (2^n))) (Ψ := fun c => ψ (place n S.o (S.loc c))/(((2:ℝ)^n)^3*amplitude ν (2^n)))
    (B := fun c => b (place n S.o (S.loc c))) (F := fun c x y d => residual S.graph S.q (Pi.single c 1+double y) (Pi.single d 1+double x))
    (fun c => div_nonneg (ha _) (by positivity)) (fun c => div_nonneg (hφ _) (by positivity)) (fun c => div_nonneg (hψ _) (by positivity))
    (fun c => hb _) fun c x y d => Bridge.Sector.residual_nonneg ..
  refine Eq.trans ?_ h
  congr 1
  rw [wordSum,pathUnit]
  simp only [Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
  field_simp

theorem read_word (hν : IsFreeBoundaryState betaChi ν) (hq : 0 ≤ S.q)
    (ha : ∀ x, 0 ≤ a x) (hφ : ∀ x, 0 ≤ φ x) (hψ : ∀ x, 0 ≤ ψ x)
    (hb : ∀ x, 0 ≤ b x) :
    4*(medium hν n S hq).read ((medium hν n S hq).spot a) [φ,ψ] b ≤
      ENNReal.ofReal (wordSum S n a φ ψ b/pathUnit ν n) := by
  rw [word_quad hν hq ha hφ hψ hb,read_quad,← quad_scale]
  refine quad_mono fun c x y d => ?_
  change 4*through S.graph S.q c x y d ≤ _
  rw [through,← mul_div_assoc,ENNReal.div_le_iff (Z_pos S.graph S.q).ne' (Z_top S.graph S.q),
    mul_comm (ENNReal.ofReal _)]
  exact le_self_add.trans (seen_paths S.graph hq c x y d).ge

theorem read_near (hν : IsFreeBoundaryState betaChi ν) (hS : Compared ν r n S) (hT : T.Wide (Faithful ν) n) (hq : 0 ≤ S.q)
    (ha : Window a r) (hφ : Window φ r) (hψ : Window ψ r) (hb : Window b r) (hL : 16 ≤ n) :
    4*(medium hν n S hq).read ((medium hν n S hq).spot a) [φ,ψ] b ≤
      4*(Long.Cone.Order.medium hν n (Long.Cone.Local.full T) (Long.Cone.Local.full_nonneg T)).read ((Long.Cone.Order.medium hν n (Long.Cone.Local.full T) (Long.Cone.Local.full_nonneg T)).spot a) [φ,ψ] b+
        ringOf (Long.Cone.Order.medium hν n (Long.Cone.Local.full T) (Long.Cone.Local.full_nonneg T)) φ ψ*
          (Long.Cone.Order.medium hν n (Long.Cone.Local.full T) (Long.Cone.Local.full_nonneg T)).read ((Long.Cone.Order.medium hν n (Long.Cone.Local.full T) (Long.Cone.Local.full_nonneg T)).spot a) [] b+
            ENNReal.ofReal (2*(((n:ℝ)+1)⁻¹*(bulkOf n 16 b*bulkOf n 16 ψ*bulkOf n 16 φ*bulkOf n 16 a))) := by
  refine (read_word hν hq ha.nonneg hφ.nonneg hψ.nonneg hb.nonneg).trans ?_
  refine (ENNReal.ofReal_le_ofReal (word_near hν hS hT ha hφ hψ hb hL)).trans ?_
  refine ENNReal.ofReal_add_le.trans (add_le_add_left ?_ _)
  exact Long.Cone.Local.word_read hν ha.nonneg hφ.nonneg hψ.nonneg hb.nonneg

end

/-! Separate two marked cells and compare them with the same cells
in the free box. The ring term vanishes after localizing the legs
at their respective marks. -/
section

open MeasureTheory Filter Set QFTInfra.Foundation NonGaussian Threshold Metric
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
open Harmonic (Limit.Joint)
open Height.Wave (Space)
open Long.Cone
open Long.Cone.State (Window flat_le)
open Long.Cone.Local hiding cell_below separated_below read_near
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ ρ₁ δ d K B : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S : ℕ → Arrival} {T : ℕ → Long.Cone.State.Arrival} {G a b f κ φ ψ : Space → ℝ} {p p' u x y : Space}

/-- Marks near two separated points. The reading at smaller radii is at most the reading at full radii, up to a small multiple of the ring. -/
theorem cell_below (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (hα : 0 ≤ α) (hG : Regular G)
    (hS : ∀ i, Compared ν ρ (v i) (S i)) (hT : ∀ i, (T i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q)
    (FM : Flat 𝒰 (Arrival.media hj.free v S hq) G α ρ) (FN : Flat 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) G α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (Arrival.media hj.free v S hq) ρ fun i => (Arrival.media hj.free v S hq i).spot κ)
    (SN : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) ρ
      fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ) (hψ : Window ψ ρ) {K₀ e : ℝ} (hK₀ : 0 < K₀) (hd : 0 < d) (hK : 0 < K) (hB : 0 < B)
    (hp : ‖p‖+2*d ≤ ρ) (hp' : ‖p'‖+2*d ≤ ρ) (h₁ : ∀ x, x ≠ 0 → ‖x‖ ≤ 3*d → K ≤ G x)
    (h₂ : ∀ u w, peak d p u ≠ 0 → peak d p' w ≠ 0 → G (u-w) ≤ B) (k₁ : ∀ x, ‖x‖ ≤ ρ → pot G κ x ≤ K₀) (k₂ : ∀ x, ‖x‖ ≤ ρ → pot G f x ≤ K₀)
    (n₁ : ∀ x, φ x ≠ 0 → ‖x-p‖ ≤ d) (n₂ : ∀ x, ψ x ≠ 0 → ‖x-p'‖ ≤ d) (he : 2*B*K₀^2/K^2 ≤ e) :
    Below 𝒰 (fun i => (Arrival.media hj.free v S hq i).read ((Arrival.media hj.free v S hq i).spot κ) [φ,ψ] f)
      (fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).read
        ((media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ) [φ,ψ] f+
          ENNReal.ofReal e*ringOf (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i) φ ψ) := by
  have hν := hj.free
  let M := Arrival.media hj.free v S hq
  let N := media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)
  let m := ∫ x, peak d 0 x
  have hm : 0 < m := peak_pos hd
  let a := peak d p
  let b := peak d p'
  have ha : Base a ρ := peak_base hd hp
  have hb : Base b ρ := peak_base hd hp'
  let φ' := trade G a κ φ
  let ψ' := trade G b f ψ
  have hφ' : Window φ' ρ := ha.trade_window hG hφ hκ.continuous (Order.Window.compact hκ) hκ.nonneg
  have hψ' : Window ψ' ρ := hb.trade_window hG hψ hf.continuous (Order.Window.compact hf) hf.nonneg
  let c := K₀/(K*m)
  have hc : 0 < c := by positivity
  have inside {g : Space → ℝ} (hg : Window g ρ) (x : Space) (hx : g x ≠ 0) : ‖x‖ ≤ ρ := by
    by_contra hn
    exact hx (hg.outside x (not_le.mp hn))
  have r₁ : ∀ x, φ' x ≤ c*φ x := trade_le hφ.nonneg hK₀.le (by positivity) (fun x hx => peak_high hG h₁ (n₁ x hx)) fun x hx => k₁ x (inside hφ x hx)
  have r₂ : ∀ x, ψ' x ≤ c*ψ x := trade_le hψ.nonneg hK₀.le (by positivity) (fun x hx => peak_high hG h₁ (n₂ x hx)) fun x hx => k₂ x (inside hψ x hx)
  -- the pair of the two legs
  have hpair : ∀ᶠ i in (𝒰:Filter ℕ), (N i).read ((N i).spot a) [] b ≤ ENNReal.ofReal (2*B*m^2) := by
    have ht := FN.plain hG ha.window hb.window
    have hl : ENNReal.ofReal (∫ x, a x*pot G b x) < ENNReal.ofReal (2*B*m^2) := by
      refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ((peak_pair hG h₂).trans_lt ?_)
      have : 0 < B*m^2 := by positivity
      linarith only [this]
    exact (ht.eventually (gt_mem_nhds hl)).mono fun i hi => hi.le
  let L : ℕ := 16
  have hL : ρ ≤ L := by norm_num [L]; exact (hS 0).radius.le
  have hbulk := bulk_limit hj h𝒰 hL ha.window hb.window hφ' hψ'
  have near : Below 𝒰 (fun i => 4*(M i).read ((M i).spot a) [φ',ψ'] b)
      (fun i => 4*((N i).read ((N i).spot a) [φ',ψ'] b+ENNReal.ofReal e*ringOf (N i) φ ψ)) := by
    refine .drop (c := fun i => ENNReal.ofReal (2*(((v i:ℝ)+1)⁻¹*(bulkOf (v i) L b*bulkOf (v i) L ψ'*bulkOf (v i) L φ'*bulkOf (v i) L a)))) ?_ hbulk
    filter_upwards [hpair,h𝒰 (hj.grows.eventually (eventually_ge_atTop L))] with i i₁ i₂
    refine (read_near hν (hS i) (hT i) (hq i) ha.window hφ' hψ' hb.window i₂).trans (add_le_add_left ?_ _)
    rw [mul_add]
    refine add_le_add_right ?_ _
    refine (mul_le_mul' (ring_mono (N i) hc.le hc.le r₁ r₂) i₁).trans ?_
    have hh : ENNReal.ofReal c*ENNReal.ofReal c*ENNReal.ofReal (2*B*m^2) ≤ 4*ENNReal.ofReal e := by
      have h4 : (4:ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
      rw [← ENNReal.ofReal_mul hc.le,← ENNReal.ofReal_mul (by positivity),h4,← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcm : c*c*(2*B*m^2) = 2*B*K₀^2/K^2 := by simp only [c]; field_simp
      rw [hcm]
      have h₀ : 0 ≤ 2*B*K₀^2/K^2 := by positivity
      linarith only [he,h₀]
    calc ENNReal.ofReal c*ENNReal.ofReal c*ringOf (N i) φ ψ*ENNReal.ofReal (2*B*m^2)
        = ENNReal.ofReal c*ENNReal.ofReal c*ENNReal.ofReal (2*B*m^2)*ringOf (N i) φ ψ := mul_right_comm ..
      _ ≤ 4*ENNReal.ofReal e*ringOf (N i) φ ψ := mul_le_mul_left hh _
      _ = _ := mul_assoc ..
  have near' : Below 𝒰 (fun i => (M i).read ((M i).spot a) [φ',ψ'] b)
      (fun i => (N i).read ((N i).spot a) [φ',ψ'] b+ENNReal.ofReal e*ringOf (N i) φ ψ) := by
    have h := near.const_mul (C := 4⁻¹) (by simp)
    simpa only [← mul_assoc,ENNReal.inv_mul_cancel (by norm_num : (4:ℝ≥0∞) ≠ 0) (by norm_num : (4:ℝ≥0∞) ≠ ⊤),one_mul] using h
  have t₁ := (change_legs FM hG hα SM hκ hf ha hb hφ hψ).1
  have t₂ := (change_legs FN hG hα SN hκ hf ha hb hφ hψ).2
  exact t₁.trans (near'.trans (t₂.add (.refl _)))

theorem separated_below (hj : Limit.Joint ν η atTop v) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : Bridge.Chain.Local.World ν η 𝒰 v) (hα : 0 ≤ α)
    (hG : Regular G) (hS : ∀ i, Compared ν ρ (v i) (S i)) (hT : ∀ i, (T i).Wide (Faithful ν) (v i)) (hq : ∀ i, 0 ≤ (S i).q)
    (FM : Flat 𝒰 (Arrival.media hj.free v S hq) G α ρ)
    (FN : Flat 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) G α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (Arrival.media hj.free v S hq) ρ fun i => (Arrival.media hj.free v S hq i).spot κ)
    (SN : ∀ κ, Window κ ρ → Start 𝒰 (media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)) ρ
      fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ)
    (hκ : Window κ ρ) (hf : Window f ρ) (hφ : Window φ ρ₁) (hψ : Window ψ ρ₁) (hρ : ρ₁ < ρ) (hδ : 0 < δ)
    (hsep : ∀ x y, φ x ≠ 0 → ψ y ≠ 0 → δ ≤ ‖x-y‖) :
    Below 𝒰 (fun i => (Arrival.media hj.free v S hq i).read ((Arrival.media hj.free v S hq i).spot κ) [φ,ψ] f)
      (fun i => (media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).read
        ((media hj.free v (fun i => full (T i)) (fun i => full_nonneg (T i)) i).spot κ) [φ,ψ] f) := by
  classical
  let M := Arrival.media hj.free v S hq
  let N := media hj.free v (fun i => full (T i)) fun i => full_nonneg (T i)
  obtain ⟨C,hC⟩ := ring_bounded hj h𝒰 W hT hφ hψ hδ hsep
  refine .absorb ENNReal.ofReal_ne_top hC fun ε hε hε' => ?_
  let e := ε.toReal
  have he : 0 < e := ENNReal.toReal_pos hε hε'
  obtain ⟨K₁,hK₁,k₁⟩ := hG.pot_bounded hκ.continuous (Order.Window.compact hκ) ρ
  obtain ⟨K₂,hK₂,k₂⟩ := hG.pot_bounded hf.continuous (Order.Window.compact hf) ρ
  let K₀ := max K₁ K₂
  have hK₀ : 0 < K₀ := lt_max_of_lt_left hK₁
  obtain ⟨B,hB,hb⟩ := hG.away (δ/2) (2*ρ) (half_pos hδ)
  -- the potential near the marks exceeds the level K
  let K := Real.sqrt (2*B*K₀^2/e)+1
  have hK : 0 < K := by positivity
  have hKe : 2*B*K₀^2/K^2 ≤ e := by
    rw [div_le_iff₀ (by positivity)]
    have h₁ : 2*B*K₀^2/e ≤ K^2 := by
      have h₂ := Real.sq_sqrt (show 0 ≤ 2*B*K₀^2/e by positivity)
      have h₃ := Real.sqrt_nonneg (2*B*K₀^2/e)
      simp only [K]
      nlinarith only [h₂,h₃]
    rw [div_le_iff₀ he] at h₁
    linarith only [h₁]
  obtain ⟨δ₀,hδ₀,hk⟩ := hG.blow K
  let d := min (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by linarith only [hρ]))
  have d₁ : 12*d ≤ δ := by linarith only [min_le_left (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))]
  have d₂ : 3*d ≤ δ₀ := by linarith only [(min_le_right (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))).trans (min_le_left _ _)]
  have d₃ : 3*d ≤ ρ-ρ₁ := by linarith only [(min_le_right (δ/12) (min (δ₀/3) ((ρ-ρ₁)/3))).trans (min_le_right _ _)]
  obtain ⟨A,χ,hχ,hsum,hdiam⟩ := exists_cells hρ hd
  let χ' (p : Space) : Space → ℝ := if p ∈ A then χ p else fun _ => 0
  have hχ' (p x : Space) : 0 ≤ χ' p x := by
    by_cases hp : p ∈ A
    · simp only [χ',hp,ite_true]; exact (hχ p hp).nonneg x
    · simp only [χ',hp,ite_false,le_refl]
  let φ' (p : Space) (x : Space) : ℝ := φ x*χ' p x
  let ψ' (p : Space) (x : Space) : ℝ := ψ x*χ' p x
  have cell {g : Space → ℝ} (hg : Window g ρ₁) (x : Space) : ∑ p ∈ A, g x*χ' p x = g x := by
    rw [← Finset.mul_sum]
    have h : ∑ p ∈ A, χ' p x = cut ρ₁ ρ x := by
      rw [← hsum]
      exact Finset.sum_congr rfl fun p hp => by simp only [χ',hp,ite_true]
    rw [h]
    by_cases hx : ‖x‖ ≤ ρ₁
    · rw [cut_one hρ hx,mul_one]
    · rw [hg.outside x (not_le.mp hx),zero_mul]
  have win {g : Space → ℝ} (hg : Window g ρ₁) (p : Space) (hp : p ∈ A) : Window (fun x => g x*χ' p x) ρ := by
    refine (Order.Window.mul hg ?_ (hχ' p)).mono hρ.le
    simp only [χ',hp,ite_true]
    exact (hχ p hp).continuous
  have hsN (i : ℕ) : ringOf (N i) φ ψ = ∑ p ∈ A, ∑ p' ∈ A, ringOf (N i) (φ' p) (ψ' p') :=
    ring_cells (N i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have hrN (i : ℕ) : (N i).read ((N i).spot κ) [φ,ψ] f = ∑ p ∈ A, ∑ p' ∈ A, (N i).read ((N i).spot κ) [φ' p,ψ' p'] f :=
    read_cells (N i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have hrM (i : ℕ) : (M i).read ((M i).spot κ) [φ,ψ] f = ∑ p ∈ A, ∑ p' ∈ A, (M i).read ((M i).spot κ) [φ' p,ψ' p'] f :=
    read_cells (M i) A (fun p x => mul_nonneg (hφ.nonneg x) (hχ' p x)) (fun p x => mul_nonneg (hψ.nonneg x) (hχ' p x)) (cell hφ) (cell hψ)
  have main : Below 𝒰 (fun i => ∑ p ∈ A, ∑ p' ∈ A, (M i).read ((M i).spot κ) [φ' p,ψ' p'] f)
      (fun i => ∑ p ∈ A, ∑ p' ∈ A, ((N i).read ((N i).spot κ) [φ' p,ψ' p'] f+ENNReal.ofReal e*ringOf (N i) (φ' p) (ψ' p'))) := by
    refine .sum A fun p hp => .sum A fun p' hp' => ?_
    by_cases z₁ : ∀ x, φ' p x = 0
    · refine .of_le (.of_forall fun i => ?_)
      have : φ' p = fun _ => 0 := funext z₁
      rw [this,read_first_zero]
      exact zero_le
    by_cases z₂ : ∀ x, ψ' p' x = 0
    · refine .of_le (.of_forall fun i => ?_)
      have : ψ' p' = fun _ => 0 := funext z₂
      rw [this,read_second_zero]
      exact zero_le
    obtain ⟨x₀,hx₀⟩ := not_forall.mp z₁
    obtain ⟨y₀,hy₀⟩ := not_forall.mp z₂
    have near {g : Space → ℝ} {p x : Space} (hp : p ∈ A) (h : g x*χ' p x ≠ 0) : ‖x-p‖ < d := by
      have h' := right_ne_zero_of_mul h
      simp only [χ',hp,ite_true] at h'
      exact hdiam p hp x h'
    have place' {g : Space → ℝ} (hg : Window g ρ₁) {p x : Space} (hp : p ∈ A) (h : g x*χ' p x ≠ 0) : ‖p‖+2*d ≤ ρ := by
      have h₁ := near hp h
      have h₂ : ‖x‖ ≤ ρ₁ := by
        by_contra hn
        exact left_ne_zero_of_mul h (hg.outside x (not_le.mp hn))
      have h₃ := norm_sub_norm_le p x
      rw [norm_sub_rev] at h₃
      linarith only [h₁,h₂,h₃,d₃]
    have q₁ := place' hφ hp hx₀
    have q₂ := place' hψ hp' hy₀
    refine cell_below hj h𝒰 hα hG hS hT hq FM FN SM SN hκ hf (win hφ p hp) (win hψ p' hp') hK₀ hd hK hB q₁ q₂
      (fun x h₀ hx => hk x h₀ (hx.trans d₂)) (fun u w hu hw => ?_) (fun x hx => (k₁ x hx).trans (le_max_left _ _))
      (fun x hx => (k₂ x hx).trans (le_max_right _ _)) (fun x hx => (near hp hx).le) (fun x hx => (near hp' hx).le) hKe
    have w₁ := peak_near hu
    have w₂ := peak_near hw
    refine hb _ ?_ ?_
    · have h₁ := hsep x₀ y₀ (left_ne_zero_of_mul hx₀) (left_ne_zero_of_mul hy₀)
      have h₂ := near hp hx₀
      have h₃ := near hp' hy₀
      have h₄ : x₀-y₀ = (x₀-p)-(u-p)+(u-w)+(w-p')-(y₀-p') := by abel
      have h₅ : ‖x₀-y₀‖ ≤ ‖x₀-p‖+‖u-p‖+‖u-w‖+‖w-p'‖+‖y₀-p'‖ := by
        rw [h₄]
        refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans
          (add_le_add_left (norm_sub_le _ _) _)) _)) _)
      linarith only [h₁,h₂,h₃,h₅,w₁,w₂,d₁]
    · have h₁ := norm_sub_norm_le u p
      have h₂ := norm_sub_norm_le w p'
      linarith only [norm_sub_le u w,h₁,h₂,w₁,w₂,q₁,q₂]
  have hee : ENNReal.ofReal e = ε := ENNReal.ofReal_toReal hε'
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,hee] at main
  change Below 𝒰 (fun i => (M i).read ((M i).spot κ) [φ,ψ] f) fun i => (N i).read ((N i).spot κ) [φ,ψ] f+ε*ringOf (N i) φ ψ
  simp only [hrM,hrN,hsN]
  exact main

end

/-! The separated comparison and the negligible contribution of
neighbouring cells give the two-mark bound for the charted graph. -/
section

open MeasureTheory Filter Set QFTInfra.Foundation NonGaussian Threshold Bridge Bridge.Prediction
open Long.Cone.Order
open Bridge.Chain
open Bridge.Chain.Local (World Leg Spread Far limitField double Forked nears pairs pairs_le cut_far tent_continuous tent_nonneg field_n_measurable)
open NearLeg (width)
open Harmonic (Limit.Joint)
open Qualification (amplitude amplitude_pos)
open Height.Wave (Space)
open Long.Cone
open Long.Cone.State (Window flat_le green Demand)
open Long.Cone.Local hiding pair_upper separated_below
open scoped Topology ENNReal
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {η α ρ ρ₁ : ℝ} {v : ℕ → ℕ} {𝒰 : Ultrafilter ℕ}
  {S : ℕ → Arrival}

/-- The bound for all windows of two marks. -/
theorem pair_upper (hj : Limit.Joint ν η atTop v) (hη : 0 < η) (hη' : η < 1/8) (h𝒰 : (𝒰:Filter ℕ) ≤ atTop) (W : World ν η 𝒰 v) (hα : 0 ≤ α)
    (hT : Forked ν 𝒰 v α) {r : Demand} (hr : r.Ample) (hE : Easy hj.free v 𝒰 r)
    (hwd : ∀ i, Compared ν ρ (v i) (S i)) (hq : ∀ i, 0 ≤ (S i).q) (hsp : Sparse 𝒰 (Arrival.media hj.free v S hq) ρ₁ ρ)
    (FM : Flat 𝒰 (Arrival.media hj.free v S hq) (clean (green ν v)) α ρ)
    (SM : ∀ κ, Window κ ρ → Start 𝒰 (Arrival.media hj.free v S hq) ρ
      fun i => (Arrival.media hj.free v S hq i).spot κ)
    : Paired ν v 𝒰 (Arrival.media hj.free v S hq) ρ₁ ρ := by
  intro κ f φ ψ B R t hκ hf hφ hψ hρ ht hB hBt hR
  classical
  have hν := hj.free
  let G := clean (green ν v)
  have hG : Regular G := regular hj hη hη'
  let N := Arrival.media hν v S hq
  let H := (limitField ν 𝒰 v t).n (flatten B) (flatten B)
  have hH : Measurable fun p : Point 2 × Point 2 => H p.1 p.2 := field_n_measurable W hBt hBt
  let φ' := trade G B κ φ
  let ψ' := trade G B f ψ
  have trade_win {g h : Space → ℝ} (hg : Window g ρ₁) (hh : Window h ρ) : Window (trade G B h g) ρ₁ :=
    Order.Window.mul hg ((hG.pot_continuous hh.continuous (Order.Window.compact hh)).div (hG.pot_continuous hB.window.continuous
      (Order.Window.compact hB.window)) fun x => (hB.pot_pos hG x).ne') fun x => div_nonneg (hG.pot_nonneg hh.nonneg x) (hB.pot_pos hG x).le
  have hφ' : Window φ' ρ₁ := trade_win hφ hκ
  have hψ' : Window ψ' ρ₁ := trade_win hψ hf
  refine .of_forall fun ε hε _ => ?_
  obtain ⟨L,hL'⟩ := exists_nat_ge ρ
  have hL : ρ₁ ≤ L := hρ.le.trans hL'
  let χ (x : Space) : ℝ := φ x+ψ x
  have hχ : Window χ ρ₁ := ⟨hφ.continuous.add hψ.continuous,fun x => add_nonneg (hφ.nonneg x) (hψ.nonneg x),
    fun x hx => by simp only [χ,hφ.outside x hx,hψ.outside x hx,add_zero]⟩
  obtain ⟨j,hclose⟩ := hsp κ f χ hκ hf hχ L hL' ε hε
  have hclose := hclose j le_rfl
  let A := pairs L j
  have hA {z : Site × Site} (hz : z ∈ A) : ¬Bridge.Chain.Local.Close z.1 z.2 := (Finset.mem_filter.mp hz).2
  -- one large free box at every scale for all separated pairs of cells
  have lim (z : Site × Site) (hz : z ∈ A) := far_limit (δ := 1/2^j) W (cell_window hφ' j z.1) (cell_window hψ' j z.2)
    (cut_far (hA hz)) hB.window.nonneg hB.window.nonneg hBt hBt ht (by positivity)
  choose! Λ₀ hΛ₀ using lim
  let Λ₁ (i : ℕ) : Finset Site := A.biUnion fun z => Λ₀ z i
  have hbox (i : ℕ) : ∃ Λ : Finset Site, Faithful ν (v i) 0 Λ ∧ r (v i) 0 Λ ∧ Λ₁ i ⊆ Λ ∧ (0:Site) ∈ Λ :=
    ((faithful_ample hν (v i) 0).and ((hr (v i) 0).and ((eventually_ge_atTop (Λ₁ i)).and (eventually_ge_atTop {(0:Site)})))).exists.imp
      fun Λ h => ⟨h.1,h.2.1,h.2.2.1,Finset.singleton_subset_iff.mp h.2.2.2⟩
  choose Λ q₁ q₂ q₃ q₄ using hbox
  let o (i : ℕ) : ↥(Λ i) := ⟨0,q₄ i⟩
  let T (i : ℕ) : Long.Cone.State.Arrival := crate (Λ i) (o i)
  have hTw (i : ℕ) : (T i).Wide (Faithful ν) (v i) := q₁ i
  let K := media hν v (fun i => full (T i)) fun i => full_nonneg (T i)
  have FN (R : ℝ) : Flat 𝒰 K G α R := flat_full (S := T) hj hη hη' h𝒰 W hT hTw R
  have SN (R : ℝ) (κ : Space → ℝ) (h : Window κ R) := hE Λ o q₂ R κ h
  have hcell (z : Site × Site) (hz : z ∈ A) : Below 𝒰 (fun i => (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f)
      fun _ => double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H := by
    have t₁ := separated_below (S := S) (T := T) hj h𝒰 W hα hG hwd hTw hq FM (FN ρ)
      SM (SN ρ) hκ hf (cell_window hφ j z.1) (cell_window hψ j z.2) hρ (show (0:ℝ) < 1/2^j by positivity) fun x y hx hy => by
        have h := Bridge.Chain.Local.apart_dist (hA hz) (X := x.ofLp) (Y := y.ofLp) (right_ne_zero_of_mul hx) (right_ne_zero_of_mul hy)
        rw [dist_eq_norm] at h
        exact h.trans (flat_le (x-y))
    have w {g : Space → ℝ} (hg : Window g ρ₁) : Window g R := Order.Window.mono hg (hρ.le.trans hR)
    have t₂ := (change_legs (FN R) hG hα (SN R) (Order.Window.mono hκ hR) (Order.Window.mono hf hR) hB hB
      (w (cell_window hφ j z.1)) (w (cell_window hψ j z.2))).1
    rw [cell_trade,cell_trade] at t₂
    have hl := hΛ₀ z hz Λ o (.of_forall fun i => (Finset.subset_biUnion_of_mem (fun z => Λ₀ z i) hz).trans (q₃ i))
    have hfin : double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H ≠ ⊤ := by
      have := double_cross (δ := 1/2^j) W (flatten_spread (cell_window hφ' j z.1)) (flatten_spread (cell_window hψ' j z.2)) (cut_far (hA hz)) hBt hBt ht (by positivity)
      simp only [H]
      rw [this]
      exact ENNReal.ofReal_ne_top
    exact t₁.trans (t₂.trans (.of_tendsto hl tendsto_const_nhds hfin hfin le_rfl))
  have hsplit (i : ℕ) : (N i).read ((N i).spot κ) [φ,ψ] f = ∑ z ∈ nears L j, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f+
      ∑ z ∈ A, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f := by
    rw [read_cells (N i) (box (L*2^j)) (fun z x => (cell_window hφ j z).nonneg x) (fun z x => (cell_window hψ j z).nonneg x)
      (cell_sum hφ hL j) (cell_sum hψ hL j),← Finset.sum_product' (f := fun z z' => (N i).read ((N i).spot κ) [cell j φ z,cell j ψ z'] f)]
    exact (Finset.sum_filter_add_sum_filter_not _ (fun p : Site × Site => Bridge.Chain.Local.Close p.1 p.2) _).symm
  have hnear : ∀ᶠ i in (𝒰:Filter ℕ), ∑ z ∈ nears L j, (N i).read ((N i).spot κ) [cell j φ z.1,cell j ψ z.2] f ≤ ε := by
    filter_upwards [hclose] with i hi
    refine (Finset.sum_le_sum fun z _ => read_marks (N i) _ (fun x => ?_) (fun x => ?_) f).trans hi
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hψ.nonneg x)) tent_nonneg
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hφ.nonneg x)) tent_nonneg
  have hfar := Below.sum A hcell
  have hparts : ∑ z ∈ A, double (flatten (cell j φ' z.1)) (flatten (cell j ψ' z.2)) H ≤ double (flatten φ') (flatten ψ') H :=
    double_parts A hH (fun z => flatten_continuous (cell_window hφ' j z.1)) (fun z => flatten_continuous (cell_window hψ' j z.2))
      (fun z X => (cell_window hφ' j z.1).nonneg _) (fun z X => (cell_window hψ' j z.2).nonneg _)
      (fun X Y => pairs_le (flatten_spread hφ') (flatten_spread hψ') hL A (Finset.filter_subset _ _)) fun X => hφ'.nonneg _
  intro ε' hε'
  filter_upwards [hnear,hfar ε' hε'] with i i₁ i₂
  change (N i).read ((N i).spot κ) [φ,ψ] f ≤ _
  rw [hsplit]
  refine (add_le_add i₁ (i₂.trans (add_le_add_left hparts _))).trans_eq ?_
  ring

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Local
end
